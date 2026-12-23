/- ================================================================================
CSQIT — 生物可逆 vs 因果单调：双结构模型的形式化
文件: CSQIT_BioCausal/BioCausal.lean
日期: 2026-12-23

================================================================================
定位与动机
================================================================================

用户直觉（2026-12-23，P-09 账本备注）：生命从两个细胞开始累积生长
诞生智慧，到年老损毁分解归尘，也是分层的一个类似过程。关键不对称：
**生物层级可逆**（生老病死走完循环），**因果层级单调**（因果熵严格
递增，只升不降）——分解归尘拆得掉生物层级，拆不掉因果刻痕。

本文件把这对不对称落成双结构模型（全部 W1，复用 CSQIT_ScaleEntropy）：

  模型：载体 Fin 6（六个时刻），标准线序为因果序；
  · 因果结构：causalEntropy（因果熵，复用 ScaleEntropy 的定义）；
  · 生物结构：bio : Fin 6 → ℕ，出生 0 → 生长 1 → 峰值 3 → 衰退 1
    → 归尘 0 → 0（生物层指标可升可降）。

  1. `causal_trace_persists`：归尘时刻（bio = 0）因果熵 ≥ 1——
     生物层级拆掉了，因果刻痕不灭。
  2. `bio_nonmonotonic`：生物层指标沿因果序非单调（2 < 3 但
     bio 2 > bio 3）——生物的塔可升可降。
  3. `causal_monotonic_instance`：同一模型中因果熵严格单调
     （复用 causalEntropy_strictMono）——两结构共存而不矛盾。
  4. `causal_entropy_ge_one_of_not_minimal`：一般定理——非极小元
     的因果熵 ≥ 1（因果刻痕不可磨灭的一般形式）。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy

namespace CSQIT.BioCausal

open CSQIT.ScaleEntropy

/-! ## 模型：六个时刻，双结构 -/

/-- 生物层指标：出生（0）→ 生长（1）→ 峰值（3）→ 衰退（1）→
    归尘（0）→ 尘（0）。沿因果序可升可降——生物的塔可逆。 -/
def bio : Fin 6 → ℕ := fun x =>
  match x.val with
  | 1 => 1
  | 2 => 3
  | 3 => 1
  | _ => 0

/-- 一般定理（W1）：**非极小元的因果熵 ≥ 1**——只要因果过去非空，
    刻痕就在。这是「因果刻痕不可磨灭」的一般形式：
    因果熵为零 ⟺ 极小元（causalEntropy_zero_iff_minimal）的逆否。 -/
theorem causal_entropy_ge_one_of_not_minimal {M : Type*} [Preorder M] [Fintype M] {x : M}
    (hx : ∃ y, y < x) : 1 ≤ causalEntropy x := by
  obtain ⟨y, hy⟩ := hx
  have hy_mem : y ∈ causalPast x := mem_causalPast_iff.mpr hy
  have hpos : 0 < (causalPast x).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
  have : 0 < causalEntropy x := hpos
  omega

/-- **归尘时刻的因果刻痕（W1）**：时刻 5 生物层归零（bio 5 = 0，
    分解归尘），但因果熵 = 5 ≥ 1——**拆得掉生物层级，拆不掉
    因果刻痕**。存在过的因果记录在因果序里是永久刻痕。 -/
theorem causal_trace_persists :
    bio 5 = 0 ∧ 1 ≤ causalEntropy (M := Fin 6) (5 : Fin 6) := by
  refine ⟨by decide, ?_⟩
  exact causal_entropy_ge_one_of_not_minimal (M := Fin 6) ⟨4, by decide⟩

/-- **生物层非单调（W1）**：2 < 3（因果上 3 在后）但 bio 2 = 3 >
    bio 3 = 1——生物层指标沿因果序先升后降，生物的塔可升可降。
    与 causalEntropy_strictMono（同载体上因果熵严格递增）共存于
    同一模型，二者不矛盾：它们是两个独立的结构。 -/
theorem bio_nonmonotonic :
    (2 : Fin 6) < 3 ∧ bio 2 > bio 3 := by
  refine ⟨by decide, ?_⟩
  decide

/-- **因果单调在同一模型中成立（W1）**：同一载体 Fin 6 上，因果熵
    沿因果序严格递增（复用 ScaleEntropy 桥 1）——生物可逆与因果
    单调在同一个模型里并存，互不矛盾。 -/
theorem causal_monotonic_instance {x y : Fin 6} (h : y < x) :
    causalEntropy y < causalEntropy x :=
  causalEntropy_strictMono h

/-- **双结构的完整对照（W1）**：同一载体上，生物塔可塌回基底层
    （bio 5 = 0），因果塔只升不降（熵 ≥ 1 且严格单调）——
    「生物分层」与「因果熵分层」是两个不同的对象。 -/
theorem bio_reversible_causal_monotonic :
    bio 5 = 0 ∧
    1 ≤ causalEntropy (M := Fin 6) (5 : Fin 6) ∧
    (∀ x y : Fin 6, y < x → causalEntropy y < causalEntropy x) := by
  refine ⟨(causal_trace_persists).1, (causal_trace_persists).2, ?_⟩
  exact fun x y h => causal_monotonic_instance h

end CSQIT.BioCausal
