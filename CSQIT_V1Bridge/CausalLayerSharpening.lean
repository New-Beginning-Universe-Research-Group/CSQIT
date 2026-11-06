/-
================================================================================
CSQIT_V1Bridge — 因果-振幅层的精确刻画（G6）
模块: CSQIT_V1Bridge.CausalLayerSharpening
版本: v0.2.0（2026-11-06）
================================================================================

上一轮（G5）给出了「无右单位元模型 ⇒ 层可构造」与「幂等元 ⇒ 层不存在」，
但这两条并不互补：前者只给充分条件，后者只给一类必要条件。本模块补上
精确刻画，并检验振幅分量在组合层中是否真的贡献了额外约束。

  §1 层存在性 ⟺ 无右作用元
      (a) 层 ⇒ ∀ x y, x∘y ≠ x        [compat + irrefl，直接]
      (b) ∀ x y, x∘y ≠ x ⇒ 层存在      [复用 G1 conditional_order + G5 相位引理]
      ⇒ Nonempty layer ↔ 无右作用元

  §2 振幅分量冗余
      任意满足 irrefl + trans + compat 的关系 r 都自动满足 phase_compat
      （因为 compat + irrefl 已经推出无右作用元，再用 G5 的相位引理）。
      于是：
        Nonempty layer ↔ ∃ r, (严格偏序 ∧ 与 compose 相容)
      即「因果-振幅层」比「相容严格偏序」没有多出任何约束；
      振幅场在组合层中不提供额外结构。

判定：以上均为 A 档（可证），且只依赖既有 W1 定义与 G1/G5 定理。

纪律：零新增 axiom、零 sorry；不改既有文件；不 import 除既有 V1Bridge
      模块之外的任何项目文件。

依赖：CSQIT_V1Bridge.CausalAmplitudeLayer（→ OrderAndFixedPoint,
      OrderAndAction, CompilerAxioms, Foundation）。
================================================================================ -/

import CSQIT_V1Bridge.CausalAmplitudeLayer

namespace CSQIT_V1Bridge

open CSQIT_W1.CompilerAxioms
open CSQIT_W1.Foundation

/-! ## §1 层存在性 ⟺ 无右作用元 -/

/-- **G6(a)（W1，A 档）**：任何因果-振幅层都强制 `compose` 没有右作用元。

    证明：`compat α β` 给出 `α ≺ α∘β`；若 `α∘β = α`，则 `α ≺ α`，
    与 `irrefl` 矛盾。注意这里没有用到 `phase_compat`。 -/
theorem layer_implies_no_right_id {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    (layer : V1CausalAmplitudeLayer (M := M) (C := C)) :
    ∀ x y : C, A.compose x y ≠ x := by
  intro x y hxy
  have hc : layer.causalOrder x (A.compose x y) := layer.compat x y
  rw [hxy] at hc
  exact layer.irrefl x hc

/-- **G6(b)（W1，A 档）**：层存在性恰好等价于无右作用元。

    (→) 是 G6(a)；(←) 是 G5 的 `layer_constructible_on_no_right_id`。
    这把上一轮「充分条件 / 一类必要条件」两条结果闭合为精确刻画：
    幂等元障碍只是无右作用元障碍的特例（`α∘α = α`，取 `y = α`）。 -/
theorem nonempty_layer_iff_no_right_id {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C] :
    Nonempty (V1CausalAmplitudeLayer (M := M) (C := C)) ↔
      (∀ x y : C, A.compose x y ≠ x) := by
  constructor
  · rintro ⟨layer⟩
    exact layer_implies_no_right_id layer
  · intro h
    exact layer_constructible_on_no_right_id (M := M) (C := C) h

/-! ## §2 振幅分量在组合层中冗余 -/

/-- **G6(c)（W1，A 档）**：`phase_compat` 不是独立约束，而是
    `irrefl + compat` 的推论。

    给定任意关系 `r`，只要它反自反并与 `compose` 相容，就已经强制
    `∀ x y, x∘y ≠ x`；再由 G5 的 `no_right_id_implies_all_phases_nonzero`
    得到所有相位非零。因此振幅场对「因果-振幅层」没有额外贡献。 -/
theorem phase_compat_of_causal_fields {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {r : C → C → Prop}
    (hirrefl : ∀ x : C, ¬ r x x)
    (hcompat : ∀ α β : C, r α (A.compose α β)) :
    ∀ α β γ : C, β = A.compose α γ → r α β →
      (@actionPhase M C A Cx γ) ≠ (0 : Real.Angle) := by
  have h_no_id : ∀ x y : C, A.compose x y ≠ x := by
    intro x y hxy
    have hc : r x (A.compose x y) := hcompat x y
    rw [hxy] at hc
    exact hirrefl x hc
  intro α β γ _ _
  exact no_right_id_implies_all_phases_nonzero (M := M) (C := C) h_no_id γ

/-- **G6(d)（W1，A 档）**：组合层与「相容严格偏序」一一对应。

    因此上一轮定义的 `V1CausalAmplitudeLayer` 中，只有 `causalOrder`
    及其序公理是实质性内容；`phase_compat` 自动成立，振幅场只是
    被检查而不被约束。用四档表述：V1 的「因果 + 振幅」独立层在 v23 中
    退化为纯因果层（A 档）。 -/
theorem nonempty_layer_iff_exists_compatible_order {M C : Type*}
    [A : AxiomA M C] [Cx : AxiomC M C] :
    Nonempty (V1CausalAmplitudeLayer (M := M) (C := C)) ↔
      ∃ r : C → C → Prop,
        (∀ x : C, ¬ r x x) ∧
        (∀ x y z : C, r x y → r y z → r x z) ∧
        (∀ α β : C, r α (A.compose α β)) := by
  constructor
  · rintro ⟨layer⟩
    exact ⟨layer.causalOrder, layer.irrefl, layer.trans, layer.compat⟩
  · rintro ⟨r, hirrefl, htrans, hcompat⟩
    exact ⟨{
      causalOrder := r
      irrefl := hirrefl
      trans := htrans
      compat := hcompat
      phase_compat := phase_compat_of_causal_fields hirrefl hcompat }⟩

end CSQIT_V1Bridge
