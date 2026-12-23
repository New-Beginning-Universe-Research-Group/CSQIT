/- ================================================================================
CSQIT — 同个体不同塔：塔依赖组织方式的形式化
文件: CSQIT_TowerVariety/TowerVariety.lean
日期: 2026-12-23

================================================================================
定位与动机
================================================================================

背景：IndependenceCheck.lean 的 tower_determined_by_individuals 说
「上层量 = 下层量的函数」——个体分量相同 ⇒ 所有层量相同。该定理的
隐含前提是**组织方式固定**（WeavingBase 结构的规则是同一个）。

用户直觉（2026-12-23）：塔不只由个体决定，还依赖组织方式——同一批
个体，不同的组织方式给出不同的塔。

本文件把这个直觉落成定理（全部 W1，纯结构 + Mathlib）：

  1. `same_carrier_different_entropy`：同一载体 Fin 4，两种序结构
     （标准线序 vs 平坦序），因果熵不同——标准序下 entropy 3 ≥ 1
     （因果过去含 2），平坦序下 entropy 3 = 0（因果过去为空）。
     **同个体、不同组织、不同的塔量**：组织方式是塔的独立自由度。
  2. `same_carrier_different_layers`：同一载体上两种单调分层给出
     不同的层分配（常数 0 分层 vs 恒等分层）。
  3. `fixed_organization_deterministic`：组织方式固定时，塔量仍是
     个体的函数——与 tower_determined_by_individuals 不矛盾，
     该定理的「函数」正是在固定组织方式的前提下成立。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy

namespace CSQIT.TowerVariety

open CSQIT.ScaleEntropy

/-! ## 1. 同一载体、两种序结构、不同的因果熵 -/

/-- 组织方式二：平坦序（任何两个不同个体都不可比——「一盘散沙」）。 -/
@[reducible]
def flatPreorder : Preorder (Fin 4) where
  le x y := x = y
  lt x y := False
  le_refl _ := rfl
  le_trans _ _ _ h h' := Eq.trans h h'
  lt_iff_le_not_ge := by
    intro a b
    exact ⟨fun h => absurd h (by simp), fun h => h.2 h.1.symm⟩

/-- 平坦序下没有严格因果（A 档）：`y < 3` 按定义就是 `False`。 -/
theorem flat_lt_3_false (y : Fin 4) :
    @LT.lt (Fin 4) flatPreorder.toLT y 3 ↔ False := Iff.rfl

/-- **同个体不同熵（W1）**：同一载体 Fin 4、同一个体 3，标准线序下
    因果熵 ≥ 1（因果过去含 2），平坦序下因果熵 = 0（因果过去为空）。

    塔量不是个体的函数，是「个体 + 组织方式」的函数——组织方式
    是塔的独立自由度。这与 tower_determined_by_individuals 不矛盾：
    那条定理在固定组织方式（WeavingBase 的规则）的前提下成立。 -/
theorem same_carrier_different_entropy :
    ∃ (p1 p2 : Preorder (Fin 4)),
      1 ≤ @causalEntropy (Fin 4) p1 inferInstance (3 : Fin 4) ∧
      @causalEntropy (Fin 4) p2 inferInstance (3 : Fin 4) = 0 := by
  refine ⟨inferInstance, flatPreorder, ?_, ?_⟩
  · -- 标准序：2 < 3，故因果过去非空，熵 ≥ 1
    refine Finset.card_pos.mpr ⟨2, mem_causalPast_iff.mpr ?_⟩
    decide
  · -- 平坦序：因果过去为空，熵 = 0
    have hempty : @causalPast (Fin 4) flatPreorder inferInstance (3 : Fin 4) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact (flat_lt_3_false y).1 (@mem_causalPast_iff (Fin 4) flatPreorder inferInstance (3 : Fin 4) y |>.mp hy)
    show ((@causalPast (Fin 4) flatPreorder inferInstance) (3 : Fin 4)).card = 0
    rw [hempty]
    simp

/-! ## 2. 同一载体、两种单调分层、不同的层分配 -/

/-- **同个体不同层（W1）**：同一载体 Fin 4 上，常数 0 分层与恒等分层
    都沿标准序单调（分层相容性），但层分配不同（个体 3 处 0 ≠ 3）。

    塔不只由个体决定，还依赖组织方式——分层（组织方式）是独立于
    载体的结构选择。 -/
theorem same_carrier_different_layers :
    ∃ g1 g2 : Fin 4 → ℕ,
      (∀ x y : Fin 4, x < y → g1 x ≤ g1 y) ∧
      (∀ x y : Fin 4, x < y → g2 x ≤ g2 y) ∧
      g1 ≠ g2 := by
  refine ⟨fun _ => 0, fun x => x.val, ?_, ?_, ?_⟩
  · exact fun x y _ => Nat.zero_le _
  · exact fun x y h => Nat.le_of_lt (Fin.lt_def.mp h)
  · intro h
    have h3 := congrFun h 3
    simp at h3

/-! ## 3. 组织方式固定时，决定性恢复 -/

/-- **固定组织的决定性（W1）**：组织方式（分层函数）固定时，塔量
    仍是个体的函数——个体相同则层量相同。这正是
    tower_determined_by_individuals 的适用范围：该定理的「函数」
    在固定组织方式的前提下成立，与本文件的「跨组织不同塔」互补。 -/
theorem fixed_organization_deterministic (g : Fin 4 → ℕ) (x y : Fin 4) (h : x = y) :
    g x = g y := by
  subst h
  rfl

end CSQIT.TowerVariety
