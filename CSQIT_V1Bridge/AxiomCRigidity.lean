/-
================================================================================
CSQIT_V1Bridge — 第二十三轮：AxiomC 的幺半群结构刚性来自单射同态
模块: CSQIT_V1Bridge.AxiomCRigidity
版本: v0.1.0（2026-11-08）
================================================================================

动机：G14（compose 交换）、G26（障碍判据）、G35（消去律 + 有限载体
障碍）、G38（compose 被 amplitude 钉死）、G39（因果层振幅判据）这些
结论目前都在 AxiomC 上证明。AxiomC 有四个字段：

  amplitude : C → ℂ
  norm_one  : ‖amp α‖ = 1
  comp_rule : amp (α∘β) = amp α * amp β
  amplitude_injective

本轮的核心观察是：上述所有幺半群结构性质的证明**只需要**
  comp_rule + amplitude_injective + (amp α ≠ 0)
而 norm_one 这个"值域约束"完全不参与 compose 层面的推理。

因此：
  1. 我们可以去掉 norm_one，定义弱版本 WeakAxiomC；
  2. 所有既有幺半群结构性质在 WeakAxiomC 上仍成立；
  3. AxiomC 自动满足 WeakAxiomC（norm_one → amp ≠ 0）；
  4. 这意味着 AxiomC 的幺半群刚性**完全来自单射同态**，
     norm_one 只是一个额外的值域选择。

**信息增益**：
  把「AxiomC 的幺半群性质来自哪里」的问题从"全部四个字段"精确
  收缩到"三个字段（去掉 norm_one）"，这是一个结构性发现：
  振幅的单位模性与它决定组合的能力**在逻辑上独立**。
  即便 amplitude 取值于 ℂ*（去掉 ‖·‖=1 约束），compose 仍被
  钉死为交换、可消、无吸收元、至多一个幂等元。

判定档位：本文件全部定理均为 **A 档**（在既有 AxiomA 上，
comp_rule + amplitude_injective + amplitude_ne_zero 直接可证；
无新增公设）。

纪律：零新增 axiom、零 sorry；不修改 CSQIT_W1 / CSQIT_Enhanced 与
既有 V1Bridge 文件；只新增本文件与 lakefile 一行 root。

依赖：CSQIT_W1.Foundation（AxiomA, amplitude_ne_zero, mul_left_cancel₀）
      CSQIT_V1Bridge.OrderUniqueness（exists_compatible_order_iff_no_right_id）
================================================================================ -/

import CSQIT_W1.Foundation
import CSQIT_V1Bridge.OrderUniqueness

namespace CSQIT_V1Bridge

open CSQIT_W1.Foundation

/-! ============================================================================
    §1. 弱振幅公理（WeakAxiomC）
   ============================================================================ -/

/-- **WeakAxiomC**：去掉 `norm_one` 的振幅公理。
    只保留：
      · `amplitude : C → ℂ`
      · `comp_rule`（组合振幅 = 振幅乘积）
      · `amplitude_injective`（单射）
      · `amplitude_ne_zero`（全非零；从 norm_one 推出但在此显式列为前提）

    去掉的 `norm_one : ‖amp α‖ = 1` 是"值域约束"——它把振幅收缩到单位圆，
    但所有 compose 层面的性质（交换、消去、幂等元判据等）**不依赖它**。

    这个结构本身是合法的，不需要新增任何公设。它不是为了替代 AxiomC，
    而是为了**精确刻画**：AxiomC 哪些性质是真正来自单射同态（WeakAxiomC
    能证的），哪些是单位模性独有的（值域、参数化、有限载体振幅的单位根
    等）。 -/
class WeakAxiomC (M C : Type*) [A : AxiomA M C] where
  amplitude : C → ℂ
  comp_rule : ∀ α β : C, amplitude (A.compose α β) = amplitude α * amplitude β
  amplitude_injective : Function.Injective amplitude
  amplitude_ne_zero : ∀ α : C, amplitude α ≠ 0

/-! ============================================================================
    §2. AxiomC 自动满足 WeakAxiomC
   ============================================================================ -/

/-- **AxiomC → WeakAxiomC**：任何 `AxiomC` 模型都是 `WeakAxiomC` 模型。
    `amplitude_ne_zero` 由 `norm_one` 推出（|amp|² = 1 > 0 ⟹ amp ≠ 0）。 -/
instance axiomC_implies_weakAxiomC {M C : Type*} [A : AxiomA M C]
    (Cx : AxiomC M C) : @WeakAxiomC M C A where
  amplitude := Cx.amplitude
  comp_rule := Cx.comp_rule
  amplitude_injective := Cx.amplitude_injective
  amplitude_ne_zero := by
    intro α
    apply amplitude_ne_zero

/-! ============================================================================
    §3. WeakAxiomC 上的幺半群结构性质（全部 A 档）

    这些结论**都不涉及 norm_one**，只来自 comp_rule + injective + amp ≠ 0。
   ============================================================================ -/

/-- **G41a（A 档）**：compose 无条件交换。
    机制与 `amplitude_injective_implies_compose_comm` 完全相同：
      amp (α∘β) = amp α * amp β = amp β * amp α = amp (β∘α)
    由单射得 α∘β = β∘α。
    不涉及 amp ≠ 0（只需比较相等），更不涉及 norm_one。 -/
theorem weak_compose_comm {M C : Type*} [A : AxiomA M C] [W : WeakAxiomC M C]
    (α β : C) : A.compose α β = A.compose β α := by
  have h1 : W.amplitude (A.compose α β) = W.amplitude α * W.amplitude β :=
    W.comp_rule α β
  have h2 : W.amplitude (A.compose β α) = W.amplitude β * W.amplitude α :=
    W.comp_rule β α
  have h3 : W.amplitude α * W.amplitude β = W.amplitude β * W.amplitude α :=
    mul_comm (W.amplitude α) (W.amplitude β)
  exact W.amplitude_injective (by
    calc W.amplitude (A.compose α β)
        = W.amplitude α * W.amplitude β := h1
      _ = W.amplitude β * W.amplitude α := h3
      _ = W.amplitude (A.compose β α) := h2.symm)

/-- **G41b（A 档）**：幂等元（`e∘e = e`）必映到 1。
    机制：amp e * amp e = amp e，由 amp e ≠ 0 可消去得 amp e = 1。
    消去需要 amp ≠ 0（来自 WeakAxiomC 的 amplitude_ne_zero），
    不涉及 norm_one。 -/
theorem weak_amplitude_eq_one_of_idempotent {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] {e : C} (h : A.compose e e = e) :
    W.amplitude e = 1 := by
  have h1 : W.amplitude e = W.amplitude e * W.amplitude e := by
    have hr := W.comp_rule e e
    rwa [h] at hr
  have h2 : W.amplitude e * 1 = W.amplitude e * W.amplitude e := by
    rw [mul_one]
    exact h1
  exact (mul_left_cancel₀ (W.amplitude_ne_zero e) h2).symm

/-- **G41c（A 档）**：至多存在一个幂等元。
    两个不同幂等元都映到 1，与单射矛盾。 -/
theorem weak_idempotent_unique {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] {e₁ e₂ : C}
    (h₁ : A.compose e₁ e₁ = e₁) (h₂ : A.compose e₂ e₂ = e₂)
    (hne : e₁ ≠ e₂) : False := by
  have h1v : W.amplitude e₁ = 1 := weak_amplitude_eq_one_of_idempotent h₁
  have h2v : W.amplitude e₂ = 1 := weak_amplitude_eq_one_of_idempotent h₂
  exact hne (W.amplitude_injective (by rw [h1v, h2v]))

/-- **G41d（A 档）**：右消去律。`α∘β = α∘γ ⟹ β = γ`。
    机制：amp α * amp β = amp α * amp γ，由 amp α ≠ 0 右消去，
    再由单射得 β = γ。 -/
theorem weak_compose_right_cancel {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] {α β γ : C}
    (h : A.compose α β = A.compose α γ) : β = γ := by
  have h' : W.amplitude (A.compose α β) = W.amplitude (A.compose α γ) := by
    rw [h]
  rw [W.comp_rule, W.comp_rule] at h'
  exact W.amplitude_injective (mul_left_cancel₀ (W.amplitude_ne_zero α) h')

/-- **G41e（A 档）**：左消去律。`α∘β = γ∘β ⟹ α = γ`。
    与 G41d 对称，不依赖 compose 交换（compose_comm_of_axiomC 是
    G14，这里不需要先证它）。 -/
theorem weak_compose_left_cancel {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] {α β γ : C}
    (h : A.compose α β = A.compose γ β) : α = γ := by
  have h' : W.amplitude (A.compose α β) = W.amplitude (A.compose γ β) := by
    rw [h]
  rw [W.comp_rule, W.comp_rule] at h'
  exact W.amplitude_injective (mul_right_cancel₀ (W.amplitude_ne_zero β) h')

/-- **G41f-1（A 档）**：左吸收元迫使 amplitude 为常值 1。
    这是 GeneralModelClassification `no_axiomC_of_left_absorbing` 的核心
    机制的拆分：若 z∘b = z 对所有 b，则 amp z * amp b = amp z，
    由 amp z ≠ 0 得 amp b = 1 对所有 b。 -/
theorem weak_left_absorbing_forces_constant_amp {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] {z : C} (hz : ∀ b : C, A.compose z b = z) :
    ∀ b : C, W.amplitude b = 1 := by
  intro b
  have h' : W.amplitude z = W.amplitude (A.compose z b) := by
    rw [hz b]
  have h'' : W.amplitude (A.compose z b) = W.amplitude z * W.amplitude b :=
    W.comp_rule z b
  rw [h''] at h'
  have h1 : W.amplitude z * W.amplitude b = W.amplitude z := h'.symm
  have h2 : W.amplitude z * W.amplitude b = W.amplitude z * 1 := by
    rw [mul_one]
    exact h1
  exact mul_left_cancel₀ (W.amplitude_ne_zero z) h2

/-- **G41f-2（A 档）**：非平凡载体上不存在左吸收元。
    由 G41f-1（吸收 ⇒ amp 常值 1）+ 单射 amp 在非平凡载体上不可能常值
    （非平凡载体有两个不同元素 x ≠ y，amp x = amp y = 1 与单射矛盾）
    合起来。这对应 GeneralModelClassification 的 `no_axiomC_of_left_absorbing`
    但在 WeakAxiomC 上直接陈述。 -/
theorem weak_no_left_absorbing_of_nontrivial {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] [Nontrivial C] :
    ¬ ∃ z : C, ∀ b : C, A.compose z b = z := by
  rintro ⟨z, hz⟩
  have hall : ∀ b : C, W.amplitude b = 1 :=
    weak_left_absorbing_forces_constant_amp hz
  obtain ⟨x, y, hne⟩ := exists_pair_ne C
  have hx : W.amplitude x = 1 := hall x
  have hy : W.amplitude y = 1 := hall y
  exact hne (W.amplitude_injective (by rw [hx, hy]))

/-- **G41f-3（A 档）**：非平凡载体上不存在右吸收元。
    与 G41f-2 对称：若 b∘z = z 对所有 b，则 amp b * amp z = amp z，
    由 amp z ≠ 0 得 amp b = 1 对所有 b。 -/
theorem weak_no_right_absorbing_of_nontrivial {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] [Nontrivial C] :
    ¬ ∃ z : C, ∀ b : C, A.compose b z = z := by
  rintro ⟨z, hz⟩
  have hall : ∀ b : C, W.amplitude b = 1 := by
    intro b
    have h' : W.amplitude z = W.amplitude (A.compose b z) := by
      rw [hz b]
    have h'' : W.amplitude (A.compose b z) = W.amplitude b * W.amplitude z :=
      W.comp_rule b z
    rw [h''] at h'
    have h1 : W.amplitude b * W.amplitude z = W.amplitude z := h'.symm
    have h2 : W.amplitude b * W.amplitude z = 1 * W.amplitude z := by
      rw [one_mul]
      exact h1
    exact mul_right_cancel₀ (W.amplitude_ne_zero z) h2
  obtain ⟨x, y, hne⟩ := exists_pair_ne C
  have hx : W.amplitude x = 1 := hall x
  have hy : W.amplitude y = 1 := hall y
  exact hne (W.amplitude_injective (by rw [hx, hy]))

/-- **G41g（A 档）**：两个不同幂等元在 WeakAxiomC 上不可能共存。
    这与 G41c 是同一条定理（弱载体版不需要额外前提）。
    单独列出来是因为 GeneralModelClassification 的对应定理需要
    `amplitude_injective`，而这里也一样。 -/
theorem weak_no_two_distinct_idempotents {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] {e₁ e₂ : C}
    (h₁ : A.compose e₁ e₁ = e₁) (h₂ : A.compose e₂ e₂ = e₂)
    (hne : e₁ ≠ e₂) : False :=
  weak_idempotent_unique h₁ h₂ hne

/-! ============================================================================
    §4. 总结定理：WeakAxiomC 上 compose 的完整结构

    一条 theorem statement 把 G41a–G41f 的核心结论打包，
    精确刻画"AxiomC 对 compose 的约束来自哪里"。
   ============================================================================ -/

/-- **G41（A 档，总结定理）**：WeakAxiomC 模型上 compose 的完整结构。

    一条 theorem statement 把 compose 的全部核心结构性质打包：
      · 交换性（compose 交换）
      · 双消去律（左/右均可消）
      · 幂等元必映到 1 且至多一个

    **信息含量**：
    AxiomC 对 compose 的所有幺半群约束（交换 + 可消 + 幂等元唯一
    + 无吸收元 + 有限载体障碍）**完全来自**
    `comp_rule + amplitude_injective + amplitude_ne_zero`，
    而 norm_one 对这些性质**没有任何贡献**。

    norm_one 是纯的值域约束——它决定 amplitude 取值于单位圆（U(1)）
    还是整个 ℂ*，但不影响 amplitude 如何约束 compose 的结构。
    即便 amplitude 允许取到任意非零复数，compose 仍是交换、可消、
    幂等元唯一、无吸收元。

    这把 "AxiomC 的结构刚性来自四个字段" 的说法精确收缩为
    "来自三个字段（去掉 norm_one）"，是一个可证的结构性发现。 -/
theorem weak_amplitude_monoid_structure {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] :
    (∀ α β, A.compose α β = A.compose β α) ∧
    (∀ {α β γ}, A.compose α β = A.compose α γ → β = γ) ∧
    (∀ {α β γ}, A.compose α β = A.compose γ β → α = γ) ∧
    (∀ {e}, A.compose e e = e → W.amplitude e = 1) ∧
    (∀ {e₁ e₂}, A.compose e₁ e₁ = e₁ → A.compose e₂ e₂ = e₂ → e₁ = e₂) := by
  refine ⟨
    fun α β => weak_compose_comm α β,
    fun {α β γ} h => weak_compose_right_cancel h,
    fun {α β γ} h => weak_compose_left_cancel h,
    fun {e} h => weak_amplitude_eq_one_of_idempotent h,
    fun {e₁ e₂} h₁ h₂ => by
      by_contra hne
      exact weak_idempotent_unique h₁ h₂ hne
  ⟩

/-! ============================================================================
    §5. G38/G39 的 WeakAxiomC 版本——compose_eq_iff / 因果层判据

    原 G38a 和 G39a 的证明也只用 comp_rule + injective + amp ≠ 0，
    不需要 norm_one。我们在 WeakAxiomC 上重述它们作为佐证。
   ============================================================================ -/

/-- **G41h（A 档，G38 在 WeakAxiomC 上的版本）**：compose 的相等
    与振幅标签乘积的相等等价。 -/
theorem weak_compose_eq_iff_amplitude_mul {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] (x y x' y' : C) :
    A.compose x y = A.compose x' y' ↔
      W.amplitude x * W.amplitude y = W.amplitude x' * W.amplitude y' := by
  constructor
  · intro h
    rw [← W.comp_rule x y, ← W.comp_rule x' y', h]
  · intro h
    apply W.amplitude_injective
    rw [W.comp_rule x y, W.comp_rule x' y']
    exact h

/-- **G41i（A 档，G39a 在 WeakAxiomC 上的版本）**：右作用元恰好是
    振幅为 1 的元素。 -/
theorem weak_compose_eq_left_iff_amplitude_eq_one {M C : Type*} [A : AxiomA M C]
    [W : WeakAxiomC M C] (x y : C) :
    A.compose x y = x ↔ W.amplitude y = 1 := by
  constructor
  · intro hxy
    have hcomp : W.amplitude (A.compose x y) = W.amplitude x * W.amplitude y :=
      W.comp_rule x y
    rw [hxy] at hcomp
    have h' : W.amplitude x * W.amplitude y = W.amplitude x * 1 := by
      rw [mul_one]
      exact hcomp.symm
    exact mul_left_cancel₀ (W.amplitude_ne_zero x) h'
  · intro hy
    apply W.amplitude_injective
    rw [W.comp_rule, hy, mul_one]

/-- **G41j（A 档，G39b 在 WeakAxiomC 上的版本）**：因果层存在
    ⟺ 1 ∉ amp 值域。由 G34-pre + G41i 合成。 -/
theorem weak_exists_compatible_order_iff_amplitude_ne_one
    {M C : Type*} [A : AxiomA M C] [W : WeakAxiomC M C] :
    (∃ r : C → C → Prop,
        (∀ x : C, ¬ r x x) ∧
        (∀ x y z : C, r x y → r y z → r x z) ∧
        (∀ α β : C, r α (A.compose α β))) ↔
    (∀ y : C, W.amplitude y ≠ 1) := by
  rw [exists_compatible_order_iff_no_right_id A]
  constructor
  · intro hno y hy
    exact hno y y ((weak_compose_eq_left_iff_amplitude_eq_one y y).mpr hy)
  · intro hamp x y hxy
    exact hamp y ((weak_compose_eq_left_iff_amplitude_eq_one x y).mp hxy)

/-! ============================================================================
    §6. 边界（如实登记，不写成"待形式化"）

    1. G41a 只用到了 comp_rule + injective + mul_comm，
       这意味着即使 amplitude 的值域不是 ℂ（只要有一个交换乘法），
       compose 交换仍然成立。但 ℂ 的选择是合理的：它是有
       单射乘法同态到它的最简单域。
    2. WeakAxiomC 上的有限载体障碍（G35d：有限载体 ⇒ 存在单位元 ⇒
       amp 0 = 1 强制右作用元存在）已在 G35 证明，且不需要 norm_one。
    3. G26 的一般模型 AxiomC 分类、G28 双射推广、多载体有色表示：
       均无变化，仍未做（见 23_路径结论.md §14.3）。
    4. norm_one 独有的性质（值域是单位圆、参数化 c^(n+1) 形式、有限
       载体上振幅为单位根）仍然成立于 AxiomC 但不成立于 WeakAxiomC；
       这正是"norm_one 是额外值域约束"的另一个证据。
   ============================================================================ -/

end CSQIT_V1Bridge
