/-
================================================================================
CSQIT_V1Bridge — 第二十四轮：因果序的「最大元不存在」与导出谱（G44）
模块: CSQIT_V1Bridge.OrderMaximality
版本: v0.1.0（2026-11-08）
================================================================================

本轮工作方向的第一问：

  **因果偏序能否在不新增公设的前提下从现有结构导出？**

G34 系列已给出三条正面/负面结论：
  · 存在性：ρ（单步可达）从 compose 定义地导出，无需公设（G34a）；
  · 最小性：ρ ⊆ 任何相容序（G34b）——所以 ρ 是典范的**最小**相容序；
  · 唯一性：相容序唯一 ⟺ ρ 全序（G34c/G34e）。

缺失的第四格：

  · **最大性**：相容序集合是否存在典范的**最大元**（包含所有相容序）？

本模块给出否定答案（A 档）：

  G44a  若两条相容序在某对点上方向相反（`r₁ x y` 与 `r₂ y x`），
        则不存在任何（哪怕只满足 irrefl + trans 的）关系同时包含二者。
        机制：传递性给出 `x ≺ x`，与反自反冲突。
  G44b  因此在「存在一对互不可达点」的模型上，相容序集合无上界，
        更无最大元。
  G44c  在乘积模型上具体成立（G17d 的非全序性提供互不可达对，
        `extReach u v` 与 `extReach v u` 给出方向相反的两条相容序）。
  G44d  **元定理**：全序性不能从纯 AxiomA 公设普遍导出——
        乘积模型是 AxiomA 的反例。

导出谱（本模块 + G34 合并）：

  | 问题                     | 答案                        | 档位 |
  |--------------------------|-----------------------------|------|
  | ρ 是否由 compose 导出？   | 是，定义地导出（无公设）      | A    |
  | 是否有典范最小相容序？     | 有，即 ρ                    | A    |
  | 是否唯一？                | 仅当 ρ 全序时               | A    |
  | 是否有典范最大相容序？     | 一般没有（除全序时）         | A    |
  | 全序性能否普遍导出？       | 不能（乘积模型反例）         | A    |

纪律：零新增 axiom、零 sorry；不修改任何既有文件。
依赖：CSQIT_V1Bridge.OrderUniqueness（→ NonTotalModel 提供乘积模型）。
================================================================================ -/

import CSQIT_V1Bridge.OrderUniqueness

namespace CSQIT_V1Bridge

open CSQIT_W1.CompilerAxioms
open CSQIT_W1.Foundation

/-! ============================================================================
    §1. G44a：方向相反的两条边排除一切共同上界
   ============================================================================ -/

/-- **G44a（A 档）**：若关系 `r` 只满足反自反与传递，且它同时包含
    `r₁` 的边 `x → y` 与 `r₂` 的边 `y → x`，则矛盾。

    这是纯序论事实，与 AxiomA 无关：传递性把 `x ≺ y ≺ x` 压成 `x ≺ x`，
    反自反随即否定它。它说明**相容序的上界不能跨越方向相反的边**。 -/
theorem no_upper_bound_of_opposite_edges {C : Type*}
    {r r₁ r₂ : C → C → Prop} {x y : C}
    (hirrefl : ∀ z : C, ¬ r z z)
    (htrans : ∀ a b c : C, r a b → r b c → r a c)
    (hs₁ : ∀ a b : C, r₁ a b → r a b)
    (hs₂ : ∀ a b : C, r₂ a b → r a b)
    (h₁ : r₁ x y) (h₂ : r₂ y x) : False :=
  hirrefl x (htrans x y x (hs₁ x y h₁) (hs₂ y x h₂))

/-- **G44b（A 档，否定式）**：在任意 AxiomA 模型上，只要存在两条相容序
    在某一对点上方向相反，就**不存在**同时包含它们的反自反传递关系——
    因此不存在包含二者的相容序，更不存在相容序集合的最大元。

    注意这里连 `compat` 都不要求——结论对更弱的关系类也成立。 -/
theorem no_maximal_compatible_order {M C : Type*}
    {r₁ r₂ : C → C → Prop} {x y : C}
    (h₁ : r₁ x y) (h₂ : r₂ y x) :
    ¬ ∃ r : C → C → Prop,
        (∀ z : C, ¬ r z z) ∧
        (∀ a b c : C, r a b → r b c → r a c) ∧
        (∀ a b : C, r₁ a b → r a b) ∧
        (∀ a b : C, r₂ a b → r a b) := by
  rintro ⟨r, hirrefl, htrans, hs₁, hs₂⟩
  exact no_upper_bound_of_opposite_edges hirrefl htrans hs₁ hs₂ h₁ h₂

/-! ============================================================================
    §2. G44c：乘积模型上的具体否证
   ============================================================================ -/

/-- **G44c（A 档）**：乘积模型上存在一对点 `u, v`，使
    `extReach u v` 与 `extReach v u` 都是相容严格偏序，且方向相反；
    因此不存在同时包含二者的反自反传递关系。

    构造：G17d 的非全序性给出互不可达对 `u, v`。
    `extReach u v` 的严格偏序性需要 `¬ρ v u`，`extReach v u` 需要
    `¬ρ u v`——恰好是互不可达对的两个方向。两条序各自在
    `(u, v)` 与 `(v, u)` 处成立（`extReach_at_pair`），故无共同上界。 -/
theorem pair_two_compatible_orders_opposite :
    ∃ u v : PairRule,
      (∀ z : PairRule, ¬ extReach pairAxiomA u v z z) ∧
      (∀ a b c : PairRule,
        extReach pairAxiomA u v a b → extReach pairAxiomA u v b c →
        extReach pairAxiomA u v a c) ∧
      (∀ z : PairRule, ¬ extReach pairAxiomA v u z z) ∧
      (∀ a b c : PairRule,
        extReach pairAxiomA v u a b → extReach pairAxiomA v u b c →
        extReach pairAxiomA v u a c) ∧
      ¬ ∃ r : PairRule → PairRule → Prop,
          (∀ z : PairRule, ¬ r z z) ∧
          (∀ a b c : PairRule, r a b → r b c → r a c) ∧
          (∀ a b : PairRule, extReach pairAxiomA u v a b → r a b) ∧
          (∀ a b : PairRule, extReach pairAxiomA v u a b → r a b) := by
  have hnt : ¬ ∀ u v : PairRule, u ≠ v → pairReach u v ∨ pairReach v u :=
    pairReach_not_total
  push_neg at hnt
  obtain ⟨u, v, hne, h₁, h₂⟩ := hnt
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · exact extReach_irrefl pairAxiomA pair_no_right_id hne h₂
  · intro a b c
    exact extReach_trans pairAxiomA pair_no_right_id hne h₂
  · exact extReach_irrefl pairAxiomA pair_no_right_id hne.symm h₁
  · intro a b c
    exact extReach_trans pairAxiomA pair_no_right_id hne.symm h₁
  · rintro ⟨r, hirrefl, htrans, hs₁, hs₂⟩
    exact no_upper_bound_of_opposite_edges hirrefl htrans hs₁ hs₂
      (extReach_at_pair pairAxiomA u v) (extReach_at_pair pairAxiomA v u)

/-! ============================================================================
    §3. G44d：元定理——全序性不可由纯 AxiomA 普遍导出
   ============================================================================ -/

/-- **G44d（A 档，元定理）**：不存在「纯 AxiomA ⇒ ρ 全序」的普遍定理。

    形式化：`¬ ∀ A : AxiomA PairRule PairRule, ρ_A 全序`。
    反例即乘积模型（G17d）：它满足 AxiomA 全部条款，但 `pairReach`
    非全序（存在互不可达的不同点）。

    含义：若要在一般模型上得到「因果序唯一」，必须**额外增加**结构假设
    （例如 ρ 全序，或 v23 的素基底/Ω 和所提供的额外算术结构）；
    这些假设不在 `AxiomA` 的签名内，因此是**公设外的选择**，不是
    「从现有结构导出」。这与 G34e 的二分完全一致。 -/
theorem not_universally_total :
    ¬ ∀ A : AxiomA Unit PairRule,
        ∀ x y : PairRule, x ≠ y → oneStepReach A x y ∨ oneStepReach A y x := by
  intro h
  apply pairReach_not_total
  intro u v hne
  exact h pairAxiomA u v hne

/-! ============================================================================
    §4. 汇总（G44）

  新增结论（全部 A 档、零新增公设、零 sorry）：

    G44a  方向相反的边排除一切共同上界（纯序论）
    G44b  相容序集合无最大元（只要存在一对方向相反的相容序）
    G44c  乘积模型上具体成立
    G44d  全序性不可由纯 AxiomA 普遍导出（乘积模型反例）

  与既有结论合起来给出「因果偏序能否从现有结构导出」的完整谱：

    · ρ 自身的导出：A 档（G34a，定义性，无需公设）。
    · 典范最小相容序：存在，即 ρ（A 档，G34b）。
    · 典范最大相容序：一般不存在（A 档，本模块 G44b/G44c）。
    · 唯一性：⟺ ρ 全序（A 档，G34e/G34f）。
    · 全序性：不可普遍导出（A 档，本模块 G44d）。

  结论（对用户问题的直接回答）：

    **因果偏序可以从现有结构导出——但只能导出「最小」的那一个（ρ），
    不能导出唯一的那个，也不能导出最大的那个。** 「唯一导出」等价于
    额外假设 ρ 全序，而该假设在 v23 主体模型（有限循环 weave）上
    甚至与层的存在性冲突（G43）。因此「不新增公设地唯一导出因果序」
    在 v23 中不可实现（A 档否定，不是 C 档诠释假设）。
   ============================================================================ -/

end CSQIT_V1Bridge
