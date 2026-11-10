/-
================================================================================
CSQIT-LayerTower · AxiomCMaximality
模块: CSQIT_LayerTower.AxiomCMaximality
把 G44（`no_maximal_compatible_order`）从纯 `AxiomA` 世界提升到 `AxiomC` 世界，
并给出「塔顶无最大相容序」的机检反例。

纪律：零新增 `axiom`、零 `sorry`；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge。

档位：
  · A 档：全部结论（复用 G44a/G44b/G17d/G34d 的机检定理，无新公设）。
  · B 档：仅 `pairTower` / `topExtReach` 两个接口定义。

缺口说明（不兜底）：本文件升级的是**模型级**结论——存在一个满足
`AxiomA + AxiomC` 的模型，其上不存在最大相容序。它不把 G44 变成
「所有 AxiomC 模型都无最大序」；后者仍是假的（全序模型有最大序）。
================================================================================ -/

import CSQIT_LayerTower.Top
import CSQIT_V1Bridge.OrderMaximality

namespace CSQIT_LayerTower

open CSQIT_W1.Foundation

/-- `PairRule` 非空（供 `univTower` 使用）。为避免与既有实例冲突，仅在本模块登记。 -/
instance pairRuleNonempty : Nonempty CSQIT_V1Bridge.PairRule :=
  ⟨⟨(1, 0), by simp⟩⟩

/-! ============================================================================
   §1. 一般判据：方向相反的两条相容边排除一切共同上界（A 档）
   ============================================================================ -/

/-- **A 档（G44a/G44b 的 `Compatible` 包装）**：若两条关系在某一对点上
    方向相反，则不存在任何 `Compatible` 关系同时包含二者。

    证明了什么：相容序集合（在 `Compatible` 意义下）无上界，更无最大元。
    不证明什么：这不排除「全体相容序共享某个**更弱**（非相容）上界」；
    也不说明该模型类普遍如此（全序模型有最大序）。 -/
theorem no_maximal_of_opposite_compatible_edges {M C : Type*} (Ax : AxiomA M C)
    {r₁ r₂ : C → C → Prop} {x y : C} (h₁ : r₁ x y) (h₂ : r₂ y x) :
    ¬ ∃ r : C → C → Prop,
      Compatible Ax r ∧
      (∀ a b : C, r₁ a b → r a b) ∧
      (∀ a b : C, r₂ a b → r a b) := by
  rintro ⟨r, hc, hs₁, hs₂⟩
  exact CSQIT_V1Bridge.no_upper_bound_of_opposite_edges hc.1 hc.2.1 hs₁ hs₂ h₁ h₂

/-! ============================================================================
   §2. `AxiomC` 模型上的反例：乘积模型（A 档）
   ============================================================================ -/

/-- **A 档（G44c + G17a 的合成）**：乘积模型 `(PairRule, a+b, exp(i·2π(√2a+√3b)) )`
    同时满足 `AxiomA` 与 `AxiomC`，且其上存在两条 `Compatible` 关系
    在 `(u,v)` 处方向相反；因此不存在同时包含二者的 `Compatible` 关系。

    证明用的 `AxiomC` 事实：`pairAxiomC` 的四个字段全部成立
    （`norm_one` / `comp_rule` / `amplitude_injective`，见 `NonTotalModel.lean`）。
    这使「无最大相容序」不再是一个纯 `AxiomA` 现象。 -/
theorem pairAxiomC_two_orders_opposite :
    ∃ u v : CSQIT_V1Bridge.PairRule,
      Compatible CSQIT_V1Bridge.pairAxiomA
        (CSQIT_V1Bridge.extReach CSQIT_V1Bridge.pairAxiomA u v) ∧
      Compatible CSQIT_V1Bridge.pairAxiomA
        (CSQIT_V1Bridge.extReach CSQIT_V1Bridge.pairAxiomA v u) ∧
      ¬ ∃ r : CSQIT_V1Bridge.PairRule → CSQIT_V1Bridge.PairRule → Prop,
        Compatible CSQIT_V1Bridge.pairAxiomA r ∧
        (∀ a b, CSQIT_V1Bridge.extReach CSQIT_V1Bridge.pairAxiomA u v a b → r a b) ∧
        (∀ a b, CSQIT_V1Bridge.extReach CSQIT_V1Bridge.pairAxiomA v u a b → r a b) := by
  obtain ⟨u, v, hi₁, ht₁, hi₂, ht₂, hno⟩ :=
    CSQIT_V1Bridge.pair_two_compatible_orders_opposite
  refine ⟨u, v, ⟨hi₁, ht₁, ?_⟩, ⟨hi₂, ht₂, ?_⟩, ?_⟩
  · exact CSQIT_V1Bridge.extReach_compat CSQIT_V1Bridge.pairAxiomA
      CSQIT_V1Bridge.pair_no_right_id
  · exact CSQIT_V1Bridge.extReach_compat CSQIT_V1Bridge.pairAxiomA
      CSQIT_V1Bridge.pair_no_right_id
  · rintro ⟨r, hc, hs₁, hs₂⟩
    exact hno ⟨r, hc.1, hc.2.1, hs₁, hs₂⟩

/-- **A 档**：存在一个同时满足 `AxiomA` 与 `AxiomC` 的模型，
    其上不存在最大相容序（把 `AxiomC` 实例显式打包进结论）。 -/
theorem exists_axiomC_model_no_maximal_order :
    ∃ (M C : Type) (_A : AxiomA M C) (_Cx : AxiomC M C),
      ∃ u v : C,
        Compatible _A (CSQIT_V1Bridge.extReach _A u v) ∧
        Compatible _A (CSQIT_V1Bridge.extReach _A v u) ∧
        ¬ ∃ r : C → C → Prop,
          Compatible _A r ∧
          (∀ a b, CSQIT_V1Bridge.extReach _A u v a b → r a b) ∧
          (∀ a b, CSQIT_V1Bridge.extReach _A v u a b → r a b) := by
  obtain ⟨u, v, h₁, h₂, hno⟩ := pairAxiomC_two_orders_opposite
  exact ⟨Unit, CSQIT_V1Bridge.PairRule, CSQIT_V1Bridge.pairAxiomA,
    CSQIT_V1Bridge.pairAxiomC, u, v, h₁, h₂, hno⟩

/-! ============================================================================
   §3. 塔顶版本：同一个反例塔（B 档定义 + A 档结论）
   ============================================================================ -/

/-- 乘积模型上的全域塔（每层都取整个载体）。 -/
abbrev pairTower : RuleTower Unit CSQIT_V1Bridge.PairRule ℕ :=
  univTower Unit CSQIT_V1Bridge.PairRule ℕ

/-- 塔顶上按「值」搬运的 `extReach`：把 `topType` 的元素还原为载体元素再取关系。 -/
def topExtReach (x y : topType pairTower) :
    topType pairTower → topType pairTower → Prop :=
  fun a b => CSQIT_V1Bridge.extReach CSQIT_V1Bridge.pairAxiomA x.1 y.1 a.1 b.1

/-- 新边在塔顶仍然被加入（`extReach_at_pair` 的值搬运）。 -/
theorem topExtReach_at_pair (x y : topType pairTower) : topExtReach x y x y :=
  CSQIT_V1Bridge.extReach_at_pair CSQIT_V1Bridge.pairAxiomA x.1 y.1

/-- **A 档**：见证塔（乘积模型上的全域塔）的**塔顶**上存在两条 `Compatible`
    关系，且在某一对点上方向相反；因此塔顶不存在最大相容序。

    证明了什么：`Doc §4` 的「典范最大序」条目在 `AxiomC` 塔顶可以出现
    **机检反例**——不是「未决」，而是「有模型、无最大序」。
    不证明什么：不证明所有 `AxiomC` 塔顶都无最大序（全序塔有唯一序，
    也就有最大序）；条件（存在一对方向相反的相容边）必须逐塔检查。 -/
theorem pairTower_top_no_maximal_order :
    ∃ x y : topType pairTower,
      Compatible (topAxiomA pairTower) (topExtReach x y) ∧
      Compatible (topAxiomA pairTower) (topExtReach y x) ∧
      ¬ ∃ r : topType pairTower → topType pairTower → Prop,
        Compatible (topAxiomA pairTower) r ∧
        (∀ a b, topExtReach x y a b → r a b) ∧
        (∀ a b, topExtReach y x a b → r a b) := by
  obtain ⟨u, v, h₁, h₂, hno⟩ := pairAxiomC_two_orders_opposite
  have hu : u ∈ top pairTower := by
    simp only [top, Set.mem_iUnion]
    exact ⟨0, Set.mem_univ _⟩
  have hv : v ∈ top pairTower := by
    simp only [top, Set.mem_iUnion]
    exact ⟨0, Set.mem_univ _⟩
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro z
      exact h₁.1 z.1
    · intro a b c
      exact h₁.2.1 a.1 b.1 c.1
    · intro a b
      exact CSQIT_V1Bridge.extReach_compat CSQIT_V1Bridge.pairAxiomA
        CSQIT_V1Bridge.pair_no_right_id a.1 b.1
  · refine ⟨?_, ?_, ?_⟩
    · intro z
      exact h₂.1 z.1
    · intro a b c
      exact h₂.2.1 a.1 b.1 c.1
    · intro a b
      exact CSQIT_V1Bridge.extReach_compat CSQIT_V1Bridge.pairAxiomA
        CSQIT_V1Bridge.pair_no_right_id a.1 b.1
  · rintro ⟨r, hc, hs₁, hs₂⟩
    exact CSQIT_V1Bridge.no_upper_bound_of_opposite_edges hc.1 hc.2.1 hs₁ hs₂
      (topExtReach_at_pair ⟨u, hu⟩ ⟨v, hv⟩)
      (topExtReach_at_pair ⟨v, hv⟩ ⟨u, hu⟩)

end CSQIT_LayerTower
