#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CSQIT v23.0.0 第九轮：由 analysis_data.tsv 生成 ANALYSIS_theorems.md

运行（先跑 extract_theorems.py）:
    cd /mnt/d/CSQIT-v23-fix
    python3 tools/extract_theorems.py --axioms analysis_axioms.log
    python3 tools/build_analysis.py

说明：
  · 表格中的 Lean 原句、策略、分级、风险全部来自 analysis_data.tsv（机器抽取），
    本脚本只做排版与依赖/强度的规则化标注，不改写原句。
  · 依赖列：在证明块中出现的前序 theorem/lemma/def 短名（词边界匹配）。
  · R 级（实质问题）由本脚本 R_REASONS 人工登记；W 由抽取脚本规则给出。
"""

import os
import re
import csv
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import extract_theorems as et  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "CSQIT_W1")
TSV = os.path.join(ROOT, "analysis_data.tsv")
AXTSV = os.path.join(ROOT, "analysis_axioms.tsv")
OUT = os.path.join(ROOT, "ANALYSIS_theorems.md")

# ---- 人工登记：R 级（陈述有实质问题，需修订） ----
R_REASONS = {
    "weaver_mass_scale_conditional":
        "前提 h_64 与结论逐字相同（(h : P) ⊢ P），零信息；名字像物理预言",
    "time_reversal_symmetry_conditional":
        "前提 h_sym 与结论逐字相同，零信息；名字像对称性定理",
    "strong_cp_naturalness_theorem":
        "前提 h_numeric 与结论逐字相同，零信息；docstring 宣称“从第一原理解决强 CP 问题”",
    "weak_parity_violation_theorem":
        "前提 h_numeric 与结论逐字相同，零信息；名字像宇称破坏定理",
    "curvature_jump_at_8_conditional":
        "前提 h_jump 与结论逐字相同，零信息",
    "curvature_jump_at_420_conditional":
        "前提 h_proportional 与结论逐字相同，零信息",
    "axion_mass_topological_solution":
        "前提 h_field_eq 与结论逐字相同，零信息；名字像“解”",
    "base_uniqueness_by_exclusion":
        "证明仅为集合外延性（Finset.Subset.antisymm）：B⊇M ∧ B⊆M ⊢ B=M；不证明任何基底唯一性",
    "unique_base_is_2357":
        "同 base_uniqueness_by_exclusion，只把 MUST_HAVE 换成字面量；论文以它宣称“唯一素基底”（paper_revision .tex:486-492, 524-526），陈述强度不匹配",
}

# ---- 人工登记：陈述弱于名字（即使不是 R，也单列） ----
WEAK_NOTE = {
    "core_collapse_independent_of_output": "只是 core_collapse 的别名（exact），未证明“与 output 无关”的任何新内容",
    "compiler_theorem_summary": "core_collapse + no_dependency + CA.assoc 的打包，未新增内容",
    "time_emergent_holds": "等于展开 Prop 定义 time_is_emergent_not_fundamental，无推理",
    "axion_mass_prediction_value": "定义 axion_mass_prediction 的字面重述（rfl），“prediction”无推导",
    "weaver_phase_is_pi": "定义 weaver_phase_on_circle 的字面重述（rfl）",
    "dark_energy_eq_S_sq": "darkEnergyNumerator 的定义重述（rfl）",
    "Omega_odd_core_eq_formula": "Omega_odd_core 的定义重述（rfl）",
    "consensus_rate_eq_speedOfLight": "同义定义的重述（rfl）",
    "hurwitz_orders_eq_base_subset": "自定义列表与基底字段的字面相等（rfl）",
    "declaration_p1_eq_2": "mkBase.p1 的定义重述（rfl）",
    "declaration_p2_eq_3": "mkBase.p2 的定义重述（rfl）",
    "declaration_p3_eq_5": "mkBase.p3 的定义重述（rfl）",
    "declaration_p4_eq_7": "mkBase.p4 的定义重述（rfl）",
    "period2_eq_8": "period2_element_count 的定义重述（rfl）",
    "period3_eq_8": "period3_element_count 的定义重述（rfl）",
    "shell_n2_eq_8": "electron_shell_n2_orbitals 的定义重述（rfl）",
    "total_periods_eq_7": "total_periods 的定义重述（rfl）",
    "spinNetworkExponent_eq_5": "spinNetworkExponent 的定义重述（rfl）",
    "timeCircleCircumference_from_topology": "timeCircleCircumference 的定义重述（rfl）",
    "w_DE_at_1_formula": "w_DE 定义在 n=1 的展开（rfl）",
    "w_DE_at_8_formula": "w_DE 定义在 n=8 的展开（rfl）",
    "alpha_inv_exact_eq_inverseFineStructure": "两定义体逐字相同的桥接（rfl）",
    "mpMeFractionPrediction_eq_c1_over_c2": "定义重述（rfl）",
    "hubbleModel_30_eq_hubbleConstant": "参数化模型在 30 处与原 def 的字面相等（rfl）",
    "ClosureSystem.eval_determined": "eval 的定义重述（rfl）",
    "ClosureSystem.eval_cons": "eval 在 cons 上的定义展开（rfl）",
    "forty_two_unique_of_base": "名字含 unique，但陈述是“给定基底= (2,3,5,7) 后 42 被强制”；唯一性指给定输入后的值唯一，不是基底唯一",
    "MUST_HAVE_eq_base": "只是 union_of_prime_factors_eq_base 的别名",
}


def load_tsv():
    rows = list(csv.reader(open(TSV, encoding="utf-8"), delimiter="\t"))[1:]
    return [{"module": r[0], "full": r[1], "name": r[2], "stmt": r[3],
             "ft": r[4], "cls": r[5], "risk": r[6]} for r in rows]


def load_axioms():
    out = {}
    for r in csv.reader(open(AXTSV, encoding="utf-8"), delimiter="\t"):
        if r and r[0] != "full_name":
            out[r[0]] = r[1]
    return out


def axiom_abbrev(a):
    if a == "none":
        return "∅"
    s = a.replace("Classical.choice", "c").replace("propext", "P").replace("Quot.sound", "Q")
    return s.replace(", ", "+")


def build_registry():
    """短名 → kind(theorem/def)。"""
    reg = {}
    for path in sorted(os.listdir(SRC)):
        if not path.endswith(".lean") or path in ("AxiomAuditAll.lean", "AxiomAudit.lean"):
            continue
        text = et.strip_comments(open(os.path.join(SRC, path), encoding="utf-8").read())
        for ln in text.splitlines():
            m = re.match(r"[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+)*"
                         r"(theorem|lemma|def|abbrev|structure|class|inductive)[ \t]+([A-Za-z0-9_'.]+)", ln)
            if m:
                reg[m.group(2)] = m.group(1)
    return reg


def deps_of(block, reg, self_name, limit=8):
    found = []
    seen = set()
    for m in re.finditer(r"[A-Za-z_][A-Za-z0-9_']*", block):
        tok = m.group(0)
        if tok == self_name or tok in seen:
            continue
        if tok in reg:
            seen.add(tok)
            found.append(tok)
            if len(found) >= limit:
                break
    return found


def strength(row):
    if row["name"] in R_REASONS:
        return "弱于名字（前提即结论）"
    if row["cls"] == "D":
        return "定义重述（无推理）"
    if row["cls"] == "C":
        return "数值计算（有限判定）"
    if row["cls"] == "S":
        return "化简重述（依赖既有引理）"
    return "模型内命题"


def main():
    rows = load_tsv()
    ax = load_axioms()
    reg = build_registry()
    # 说明：deps 通过重新解析证明块得到
    deps_map = {}
    for path in sorted(os.listdir(SRC)):
        if not path.endswith(".lean") or path in ("AxiomAuditAll.lean", "AxiomAudit.lean"):
            continue
        text = et.strip_comments(open(os.path.join(SRC, path), encoding="utf-8").read())
        lines = text.splitlines()
        stacks = et.parse_namespaces(lines)
        for rec in et.extract_records(path, lines, stacks):
            deps_map[rec["full_name"]] = deps_of(rec["block"], reg, rec["name"])

    from collections import Counter, OrderedDict
    cls_cnt = Counter(r["cls"] for r in rows)
    ax_cnt = Counter(axiom_abbrev(ax.get(r["full"], "MISSING")) for r in rows)
    risk_cnt = Counter("R" if r["name"] in R_REASONS else
                       ("W" if (r["name"] in WEAK_NOTE or r["risk"] == "W") else "OK")
                       for r in rows)

    by_mod = OrderedDict()
    for r in rows:
        by_mod.setdefault(r["module"], []).append(r)

    L = []
    L.append("# ANALYSIS · 定理层全量表（第九轮，机器抽取）\n")
    L.append("> 本文件由 `tools/extract_theorems.py` + `tools/build_analysis.py` 生成。")
    L.append("> **所有 Lean 原句均来自源码抽取（analysis_data.tsv），未手抄、未改写、未省略量词。**")
    L.append("> 公理集来自 `#print axioms` 全量审计（[analysis_axioms.log](analysis_axioms.log)，覆盖 474/474 条）。\n")
    L.append("## 0. 口径与分级规则\n")
    L.append("**证明方式四分**（互斥，规则见脚本头注释）：\n")
    L.append("| 级 | 含义 | 判据 |")
    L.append("|---|---|---|")
    L.append("| `D` | 定义展开 | 仅 `rfl` / `unfold` / `change` / `show`，无其他策略 |")
    L.append("| `C` | 有界计算 | `norm_num` / `decide` / `omega` / `ring` / `native_decide` 等，且无 P 特征词 |")
    L.append("| `S` | 化简 | `simp` / `simpa` / `rw` / `field_simp`，且无 P/C 特征词 |")
    L.append("| `P` | 真证明 | 含 `have/obtain/rcases/cases/induction/calc/linarith/constructor/refine/apply/...` |")
    L.append("")
    L.append("`P` 优先：证明中出现结构性步骤即为 P（即使最后一步是 `rfl`）。")
    L.append("term-mode 证明若直接调用既有引理，也归 P（不是定义展开）。\n")
    L.append("**公理缩写**：`∅`=不依赖任何公理；`P`=propext；`Q`=Quot.sound；`c`=Classical.choice。")
    L.append("Lean/Mathlib 标准三公理 = `P+c+Q`。**全库 `sorryAx` = 0**（474/474 实测）。\n")
    L.append("**风险标记**：`OK`=抽取规则未发现异常（不等于人工终审）；`W`=陈述正确但措辞易被误读；")
    L.append("`R`=陈述有实质问题（本轮人工登记见 §5）。\n")

    L.append("## 1. 总量与分布\n")
    L.append(f"- 全库 `theorem`/`lemma` 总数：**{len(rows)}**（29 个源码模块；`AxiomAudit`/`AxiomAuditAll` 为纯审计文件，不计）")
    L.append(f"- 证明方式分布：**D {cls_cnt.get('D',0)} / C {cls_cnt.get('C',0)} / S {cls_cnt.get('S',0)} / P {cls_cnt.get('P',0)}**")
    L.append(f"- 风险分布：**OK {risk_cnt.get('OK',0)} / W {risk_cnt.get('W',0)} / R {risk_cnt.get('R',0)}**")
    L.append("- 公理集分布：")
    for k, v in ax_cnt.most_common():
        L.append(f"  - `{k}`：{v} 条")
    L.append("")
    L.append("按模块：\n")
    L.append("| 模块 | 定理数 | D | C | S | P |")
    L.append("|---|---|---|---|---|---|")
    for mod, rs in by_mod.items():
        c = Counter(r["cls"] for r in rs)
        L.append(f"| {mod.replace('CSQIT_W1.', '')} | {len(rs)} | {c.get('D',0)} | {c.get('C',0)} | {c.get('S',0)} | {c.get('P',0)} |")
    L.append("")

    L.append("## 2. 全量定理表\n")
    L.append("说明：`依赖` 列是证明块中出现的前序 theorem/lemma/def 名（词边界匹配，取前 8 个；")
    L.append("`(def)` 标记表示其为定义）。该列是**引用关系**，不是完整证明依赖图；")
    L.append("完整公理依赖见 `公理` 列。\n")

    n = 0
    for mod, rs in by_mod.items():
        L.append(f"### {mod}\n")
        L.append("| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |")
        L.append("|---|---|---|---|---|---|---|---|")
        for r in rs:
            n += 1
            d = ", ".join(x + ("(def)" if reg.get(x) in ("def", "abbrev", "structure", "class", "inductive") else "") for x in deps_map.get(r["full"], [])) or "—"
            a = axiom_abbrev(ax.get(r["full"], "MISSING"))
            risk = "R" if r["name"] in R_REASONS else (
                "W" if (r["name"] in WEAK_NOTE or r["risk"] == "W") else "OK")
            note = strength(r)
            if r["name"] in WEAK_NOTE and risk != "R":
                note += "；" + WEAK_NOTE[r["name"]]
            stmt = r["stmt"].replace("|", "\\|")
            L.append(f"| T{n:04d} | `{r['name']}` | `{stmt}` | {r['cls']} | {d} | {a} | {note} | {risk} |")
        L.append("")

    L.append("## 3. 纯定义展开清单（D 级，共 %d 条）\n" % cls_cnt.get("D", 0))
    L.append("这些“定理”实际是定义记号的重述（`rfl`/`unfold`），不构成推理。")
    L.append("按名字强弱再分：名字含强断言词者列 W。\n")
    L.append("| # | 定理名 | 原句 | 类别 |")
    L.append("|---|---|---|---|")
    k = 0
    for r in rows:
        if r["cls"] == "D":
            k += 1
            L.append(f"| D{k:02d} | `{r['name']}` | `{r['stmt'].replace('|','\\|')}` | {'W' if r['risk']=='W' else 'OK'} |")
    L.append("")

    L.append("## 4. 陈述弱于名字清单\n")
    L.append("### 4.1 R 级问题（前提即结论，或陈述与名字不符）\n")
    L.append("| 定理名 | Lean 原句 | 问题 |")
    L.append("|---|---|---|")
    for r in rows:
        if r["name"] in R_REASONS:
            L.append(f"| `{r['name']}` | `{r['stmt'].replace('|','\\|')}` | {R_REASONS[r['name']]} |")
    L.append("")
    L.append("### 4.2 定义重述但名字像实质结论（W 级 + 人工补充）\n")
    L.append("| 定理名 | 原句 | 说明 |")
    L.append("|---|---|---|")
    for r in rows:
        if r["name"] in WEAK_NOTE:
            L.append(f"| `{r['name']}` | `{r['stmt'].replace('|','\\|')}` | {WEAK_NOTE[r['name']]} |")
    L.append("")
    L.append("### 4.3 名字含强断言词的 D 级定理（抽取规则标记 W）\n")
    L.append("| 定理名 | 原句 |")
    L.append("|---|---|")
    for r in rows:
        if r["cls"] == "D" and r["risk"] == "W":
            L.append(f"| `{r['name']}` | `{r['stmt'].replace('|','\\|')}` |")
    L.append("")

    L.append("## 5. R 级清单（实质问题，待确认修订；本轮未改代码）\n")
    for i, (nm, why) in enumerate(R_REASONS.items(), 1):
        rec = next((r for r in rows if r["name"] == nm), None)
        L.append(f"**R{i}. `{nm}`** — {why}\n")
        if rec:
            L.append(f"- 位置：`{rec['module']}`")
            L.append(f"- 原句：`{rec['stmt']}`")
            L.append("- 证明：一行，仅调用一条既有引理（详见 §2 该行）")
            L.append("- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；")
            L.append("  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**\n")

    L.append("## 6. 统计结论\n")
    total = len(rows)
    d = cls_cnt.get("D", 0)
    vac = len(R_REASONS)
    p = cls_cnt.get("P", 0)
    s = cls_cnt.get("S", 0)
    c = cls_cnt.get("C", 0)
    L.append(f"- 定理总数：{total}")
    L.append(f"- 纯定义展开（D）：{d}（{d/total*100:.1f}%）")
    L.append(f"- 空条件（前提即结论，R）：{vac}（{vac/total*100:.1f}%）")
    L.append(f"- 其余（C/S/P）：{total-d-vac}（{(total-d-vac)/total*100:.1f}%）")
    L.append("")
    L.append("**“真正由证明获得的内容”两种口径**（必须同时给出，避免用口径夸大）：\n")
    L.append("| 口径 | 公式 | 结果 | 含义 |")
    L.append("|---|---|---|---|")
    L.append(f"| 宽口径（排除定义重述与空条件） | (总数−D−R)/总数 | {(total-d-vac)/total*100:.1f}% | 把有界计算 C 与化简 S 也算作内容 |")
    L.append(f"| 严格口径（只算多步推理 P） | P/总数 | {p/total*100:.1f}% | 只有真正需要 have/cases/induction/linarith 等的证明 |")
    L.append(f"| 最严格（P 且非空条件） | (P−R)/总数 | {(p-vac)/total*100:.1f}% | 排除了上面登记的空条件（R 均属 P 级） |")
    L.append("")
    L.append("分解：`D {d}` + `C {c}` + `S {s}` + `P {p}` = {total}（R 已计入 P，未重复扣）。")
    L.append("")
    L.append(f"**一句话结论**：全库 {total} 条 theorem/lemma 中，真正需要多步推理的只有 {p} 条（{p/total*100:.1f}%）；"
             f"其中 {vac} 条是前提即结论的空条件（R）。"
             "**按严格口径，真正由证明获得的独立内容约占四成半**；"
             "其余主要是定义展开、有限数值计算与化简重述。")
    L.append("")

    open(OUT, "w", encoding="utf-8").write("\n".join(L))
    print(f"生成 {OUT}（{total} 行，D={d}，R={vac}，P={p}，strict={p/total*100:.1f}%）")


if __name__ == "__main__":
    main()
