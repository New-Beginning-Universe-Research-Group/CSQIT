import CSQIT_W1.IndependenceCheck

/-! ============================================================================
CSQIT v23.0.0 严格化 — 第八轮任务 4：144 个 SatisfiesAnyQ 解的族结构
文件: CSQIT_W1/SolsAnyFamilies.lean
日期: 2026-11-05

范围：[1,12]⁴ 内的 SatisfiesAnyQ 解（第四轮 `solsAnyUpTo_12_count` = 144）。

结论（编译期 `#eval` 实测输出）：
  7 个多重集族 ——
    {1,2,9,9}, {1,3,11,12}, {2,3,5,7}, {2,3,5,10},
    {2,3,6,7}, {2,3,7,12}, {2,4,4,6}
  与第四轮 SatisfiesQ（强谓词，36 解）的 7 族**完全相同**。

族内有序解计数（独立枚举复核）：
  {1,2,9,9}: 12（4!/2!）  {2,4,4,6}: 12（4!/2!）
  其余 5 族各 24（4!）。合计 12 + 24×5 + 12 = 144，与
  `solsAnyUpTo_12_count` 一致。

**如实登记（未形式化）**：上述族分类与逐族计数由 `#eval`（Lean 编译期
计算）与独立枚举复核确认，但**未**写成 Lean 定理——`decide` 对
`List.eraseDups`/排序层归约超时（> 570 s，实测超时）。
因此本条目的证据等级是"编译期计算 + 独立复核"，不是"定理 + 公理审计"。
未来若需提升，可改用 `native_decide`，但那会引入不可审计的
`Lean.ofReduceBool`，与"零新增 axiom"约束冲突——故不做。
-/

namespace CSQIT_W1.SolsAnyFamilies

open IndependenceCheck

/-- 四元组排序（可计算排序网络）。 -/
def sort4 (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a', b') := if a ≤ b then (a, b) else (b, a)
  let (c', d') := if c ≤ d then (c, d) else (d, c)
  let (a'', c'') := if a' ≤ c' then (a', c') else (c', a')
  let (b'', d'') := if b' ≤ d' then (b', d') else (d', b')
  let (b'', c'') := if b'' ≤ c'' then (b'', c'') else (c'', b'')
  (a'', b'', c'', d'')

/-- 四元组排序（把有序解折叠到多重集族）。 -/
def sortedTup (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  sort4 t.1 t.2.1 t.2.2.1 t.2.2.2

/-- 解列表的族集合（排序后去重）。 -/
def familiesOf (l : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  (l.map sortedTup).eraseDups

/-- 编译期实测：7 族（见文件头结论）。 -/
def _familiesEval := familiesOf (solsAnyUpTo 12)
#eval _familiesEval

/-- 编译期实测：逐族有序解计数（与文件头的 12/24 表一致）。 -/
def _familyCountsEval :=
  (familiesOf (solsAnyUpTo 12)).map
    (fun f => (f, ((solsAnyUpTo 12).filter (fun t => sortedTup t = f)).length))
#eval _familyCountsEval

end CSQIT_W1.SolsAnyFamilies
