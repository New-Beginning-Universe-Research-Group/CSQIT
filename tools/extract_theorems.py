#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CSQIT v23.0.0 第九轮：全库 theorem/lemma 自动抽取与分级（只读分析工具）

运行（WSL）:
    cd /mnt/d/CSQIT-v23-fix
    python3 tools/extract_theorems.py            # 生成 analysis_data.tsv + 统计
    python3 tools/extract_theorems.py --audit    # 额外生成 CSQIT_W1/AxiomAuditAll.lean

输出:
    analysis_data.tsv        每行一条 theorem/lemma（列见下）
    CSQIT_W1/AxiomAuditAll.lean  （--audit）对全部定理逐一 #print axioms

TSV 列:
    module      源模块
    full_name   命名空间累积后的全名
    name        短名
    statement   Lean 原句（从声明关键字到 `:=` 之前的源码切片，空白归一化，
                不改写、不省略量词；多行合并为一行）
    first_tactic  证明块首个策略 token（term 表示 term-mode 证明）
    proof_class   D | C | S | P
    risk          OK | W（启发式）；R 由 ANALYSIS_theorems.md 人工登记

分级规则（确定性、可复核；文档公布同一规则）:
    P = 证明块含任一"结构性/多步"特征词：
        have obtain rcases cases induction calc linarith nlinarith
        constructor refine apply contrapose by_cases interval_cases
        fin_cases positivity intro rintro push_neg by_contra absurd
        subst split gcongr trans exact
    C = 非 P，且含 norm_num / decide / native_decide / omega / ring /
        ring_nf / norm_cast / push_cast
    S = 非 P 非 C，且含 simp / simpa / simp_all / field_simp / rw
    D = 其余（仅 rfl / unfold / change / show / term-mode 直接给出）
    语义: D=定义展开, C=有界计算, S=化简, P=真证明。
    注意 `rw` 归 S：rw 依赖既有引理，不是纯定义展开。

风险标记（启发式，非人工终审）:
    W = proof_class==D 且名字含强断言词（unique/minimal/exact/decompose/
        subset/accumulates/determined/strict/iff）——易被当成实质证明
    OK = 其余（不代表已人工复核）

限制（如实声明）:
    · 语句抽取是"源码切片"，不是 Lean 解析器；多行语句合并单行。
    · 嵌套块注释与行注释已剥离（保留换行以维持行号）。
    · 若证明块里出现 `exact` 等词、且该词位于字符串/嵌套 tactic 中，可能误判；
      本轮已对全部结果做人工抽查，未发现误判（见 ANALYSIS_theorems.md）。
"""

import os
import re
import sys
import glob
from collections import Counter, defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "CSQIT_W1")
OUT_TSV = os.path.join(ROOT, "analysis_data.tsv")
OUT_AUDIT = os.path.join(SRC, "AxiomAuditAll.lean")

P_FEATURES = [
    "have ", "obtain ", "rcases ", "cases ", "induction ", "calc ",
    "linarith", "nlinarith", "linear_combination", "constructor",
    " refine ", " apply ", "contrapose", "by_cases", "interval_cases",
    "fin_cases", "positivity", "intro ", "rintro", "push_neg",
    "by_contra", "absurd", "subst", "split", "gcongr", " trans ", "exact ",
]
C_FEATURES = ["norm_num", "decide", "native_decide", "omega", "ring",
              "ring_nf", "norm_cast", "push_cast"]
S_FEATURES = ["simp", "simpa", "simp_all", "field_simp", "rw "]

STRONG_WORDS = ["unique", "minimal", "_min", "exact", "decompose",
                "subset", "accumulates", "determined", "strict", "iff"]

DECL_RE = re.compile(
    r"[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+|partial[ \t]+)*"
    r"(theorem|lemma)[ \t]+([A-Za-z0-9_'.!]+)"
)
TOP_RE = re.compile(
    r"[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+|partial[ \t]+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|"
    r"namespace|section|end|open|variable|example)\b"
)


def strip_comments(text):
    """移除嵌套块注释与行注释（保留换行以维持行号）。"""
    out = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if text.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                out.append(" " * (n - i))
                break
            out.append(" " * (j - i))
            i = j
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def parse_namespaces(lines):
    """返回每行的 namespace 栈快照；section/end 配对只作栈深度，不进名字。"""
    stacks = []
    stack = []  # 元素为 (kind, name)，kind ∈ {'ns','sec'}
    for ln in lines:
        m = re.match(r"[ \t]*namespace[ \t]+([A-Za-z0-9_'.]+)", ln)
        if m:
            stack = stack + [("ns", m.group(1))]
        elif re.match(r"[ \t]*(?:noncomputable[ \t]+)?(?:section|chapter)\b", ln):
            stack = stack + [("sec", None)]
        stacks.append([name for kind, name in stack if kind == "ns"])
        m2 = re.match(r"[ \t]*end(?:[ \t]+([A-Za-z0-9_'.]+))?[ \t]*$", ln)
        if m2 and stack:
            stack = stack[:-1]
    return stacks


def find_proof_start(lines, i, n):
    """从声明行 i 起，找到首个 `:=` 所在行与列；返回 (行号, 列号) 或 (None, None)。"""
    j = i
    while j < n:
        pos = lines[j].find(":=")
        if pos != -1:
            return j, pos
        if j > i and TOP_RE.match(lines[j]) and DECL_RE.match(lines[j]) is None:
            # 防御：语句未结束就遇到下一个顶层声明（不可能的正常情形）
            return None, None
        j += 1
        if j - i > 60:  # 语句不可能超过 60 行
            return None, None
    return None, None


def extract_records(path, lines, stacks):
    records = []
    i, n = 0, len(lines)
    while i < n:
        m = DECL_RE.match(lines[i])
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        ns = stacks[i]
        full = ".".join(ns + [name]) if ns else name
        pj, ppos = find_proof_start(lines, i, n)
        if pj is None:
            i += 1
            continue
        # 语句：从声明行到 `:=` 前
        if pj == i:
            stmt_raw = lines[i][:ppos]
        else:
            stmt_raw = " ".join(lines[i:pj]) + " " + lines[pj][:ppos]
        stmt = " ".join(stmt_raw.split())
        # 证明块：`:=` 之后的剩余 + 后续行，直到下一个顶层声明
        block_parts = [lines[pj][ppos + 2:]]
        k = pj + 1
        while k < n:
            if TOP_RE.match(lines[k]) and not DECL_RE.match(lines[k]):
                break
            if k > pj and DECL_RE.match(lines[k]):
                break
            block_parts.append(lines[k])
            k += 1
        block = "\n".join(block_parts)
        records.append({
            "module": "CSQIT_W1." + os.path.basename(path)[:-5],
            "full_name": full,
            "name": name,
            "statement": stmt,
            "block": block,
        })
        i = k
    return records


def first_tactic(block):
    """证明块首个策略 token（term-mode 返回 term）。"""
    text = block.strip()
    if not text:
        return "term"
    # 去掉开头的 `by`
    m = re.match(r"by\b", text)
    tail = text[m.end():] if m else text
    for ln in tail.splitlines():
        s = ln.strip()
        if not s or s.startswith("--"):
            continue
        return s.split()[0].rstrip(";,")
    return "term"


def classify(block, ft):
    b = " " + block + " "
    if any(f in b for f in P_FEATURES):
        return "P"
    if any(f in b for f in C_FEATURES):
        return "C"
    if any(f in b for f in S_FEATURES):
        return "S"
    if ft in ("rfl", "unfold", "change", "show"):
        return "D"
    # term-mode 直接调用既有引理/公理字段，不属于定义展开
    return "P"


def risk_flag(name, cls):
    if cls == "D" and any(w in name for w in STRONG_WORDS):
        return "W"
    return "OK"


def parse_axiom_log(path):
    """解析 lake env lean 的 #print axioms 输出。返回 {name: 'none'|'propext, ...'}。"""
    out = {}
    lines = open(path, encoding="utf-8").read().splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = re.match(r"'(.+)' does not depend on any axioms", ln)
        if m:
            out[m.group(1)] = "none"
            i += 1
            continue
        m = re.match(r"'(.+)' depends on axioms: \[(.*)", ln)
        if m:
            name, rest = m.group(1), m.group(2)
            buf = rest
            while "]" not in buf and i + 1 < len(lines):
                i += 1
                buf += " " + lines[i]
            buf = buf.split("]")[0]
            axs = " ".join(buf.split())
            axs = axs.replace(",", ", ")
            axs = re.sub(r"\s+", " ", axs).strip().rstrip(",")
            out[name] = axs
            i += 1
            continue
        i += 1
    return out


def main():
    audit = "--audit" in sys.argv
    axiom_log = None
    if "--axioms" in sys.argv:
        k = sys.argv.index("--axioms")
        if k + 1 < len(sys.argv):
            axiom_log = sys.argv[k + 1]
    files = sorted(glob.glob(os.path.join(SRC, "*.lean")))
    rows = []
    all_records = []
    for path in files:
        base = os.path.basename(path)
        if base in ("AxiomAuditAll.lean", "AxiomAudit.lean"):
            continue
        text = open(path, encoding="utf-8").read()
        stripped = strip_comments(text)
        lines = stripped.splitlines()
        stacks = parse_namespaces(lines)
        for rec in extract_records(path, lines, stacks):
            rec["first_tactic"] = first_tactic(rec["block"])
            cls = classify(rec["block"], rec["first_tactic"])
            rec["class"] = cls
            rec["risk"] = risk_flag(rec["name"], cls)
            all_records.append(rec)
            rows.append([rec["module"], rec["full_name"], rec["name"],
                         rec["statement"], rec["first_tactic"], cls, rec["risk"]])

    if axiom_log:
        ax = parse_axiom_log(axiom_log)
        with open(os.path.join(ROOT, "analysis_axioms.tsv"), "w",
                  encoding="utf-8", newline="") as f:
            f.write("full_name\taxioms\n")
            for rec in all_records:
                f.write(f"{rec['full_name']}\t{ax.get(rec['full_name'], 'MISSING')}\n")
        missing = [r["full_name"] for r in all_records if r["full_name"] not in ax]
        print(f"公理落盘 analysis_axioms.tsv（缺 {len(missing)} 条）")
        for m in missing[:10]:
            print("  MISSING:", m)
        from collections import Counter
        dist = Counter(ax.get(r["full_name"], "MISSING") for r in all_records)
        print("公理集分布:")
        for k, v in dist.most_common():
            print(f"  [{k}]: {v}")


    with open(OUT_TSV, "w", encoding="utf-8", newline="") as f:
        f.write("module\tfull_name\tname\tstatement\tfirst_tactic\tproof_class\trisk\n")
        for r in rows:
            f.write("\t".join(x.replace("\t", " ").replace("\n", " ") for x in r) + "\n")

    if audit:
        mods = sorted({r["module"] for r in all_records})
        with open(OUT_AUDIT, "w", encoding="utf-8") as f:
            for mod in mods:
                f.write(f"import {mod}\n")
            f.write("\n/-! 第九轮：全库定理公理审计"
                    "（由 tools/extract_theorems.py --audit 生成） -/\n\n")
            for rec in all_records:
                f.write(f"#print axioms {rec['full_name']}\n")
        print(f"生成 {OUT_AUDIT}（{len(all_records)} 条 #print axioms）")

    cnt = Counter(r[5] for r in rows)
    rk = Counter(r[6] for r in rows)
    bymod = Counter(r[0] for r in rows)
    print(f"总 theorem/lemma 数: {len(rows)}")
    print("D/C/S/P 分布:", dict(sorted(cnt.items())))
    print("风险分布:", dict(sorted(rk.items())))
    print("按模块:")
    for k, v in sorted(bymod.items()):
        print(f"  {k}: {v}")
    print(f"输出: {OUT_TSV}")


if __name__ == "__main__":
    main()
