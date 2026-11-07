/-
================================================================================
CSQIT_V1Bridge — 第二十轮：振幅层的代数结构（G35）与粗粒化刚性（G36）
模块: CSQIT_V1Bridge.AmplitudeStructure
版本: v0.1.0（2026-11-08）
================================================================================

现场：上一轮（G34）把因果序唯一性二分推广到任意 `AxiomA` 模型。
`BOUNDARIES.md` §19.4 仍登记两项未做：
  ① 「任意 AxiomA 模型的 AxiomC 空间完整分类」；
  ② 「有限载体 AxiomC 的一般 n（`ZMod n`）版本」（§18.5 有工具层阻塞）。

本模块不从「分类空间有多大」入手（那是集合级问题），而是从
**AxiomC 对模型施加的代数约束**入手，给出对任意模型成立的结构定理。
核心事实：`AxiomC` 把 `compose` 编码成一个到单位圆的**单射幺半同态**
（`amplitude` 本身），于是单位圆的可消性反向传递回 `C`：

  §1  G35a：`AxiomC` ⇒ 左/右消去律（任意模型、任意载体）。
  §2  G35b：幂等元 ⇒ 振幅为 1；且幂等元必是**双边单位元**。
      这是本模块最实质的新结构：幂等元不是「吸收/退化」，而是
      唯一可能的单位元；反之单位元也是唯一幂等元。
  §3  G35c：有限载体 + `AxiomC` ⇒ 存在双边单位元（经典
      「有限可消幺半群是群」的弱形式，只用 `Finite.injective_iff_surjective`）。
      推论：有限载体上无右作用元不成立 ⇒ **因果层不可能**
      （与 G7 的有限半群论证独立、且只经振幅层的机制）。
  §4  G35d：有限载体 + `AxiomC` ⇒ 每个振幅都是单位根（存在 n>0，
      `amplitude α ^ n = 1`）。这把 §19.4 的「一般 n 有限载体版本」
      从 `ZMod`/`Bool` 特例升级为**任意有限载体**的定理，不需要
      `ZMod n` 的代数塔（绕开 §18.5 的工具层阻塞）。
  §5  G36：振幅守恒的映射必为单射；若还满射则必为双射。
      即：**不存在合并不同振幅标签的非平凡粗粒化**。「RG 流」若
      保持振幅标注，就没有自由度。

判定档位：全部 A 档（可证；零新增公设，零新增公理）。
新增定义只有 `compPow`（幂的递归包装，纯定义，不是公设）。
纪律：零新增 axiom、零 sorry；不修改 CSQIT_W1 / CSQIT_Enhanced /
      既有 V1Bridge 文件；只新增本文件与 lakefile 一行 root。
依赖：CSQIT_W1.Foundation（AxiomA / AxiomC / amplitude_ne_zero）。
================================================================================ -/

import CSQIT_W1.Foundation
import Mathlib.Data.Fintype.Card

namespace CSQIT_V1Bridge

open CSQIT_W1.Foundation

/-! ============================================================================
    §1. G35a：AxiomC ⇒ 消去律
   ============================================================================ -/

/-- **G35a-1（W1，A 档）**：右消去律。
    `α∘β = α∘γ ⟹ β = γ`。

    机制：取振幅，`comp_rule` 把等式变成 `amp α * amp β = amp α * amp γ`；
    `amplitude_ne_zero` 允许在 ℂ 中左消去。**不需要交换性、不需要载体假设。** -/
theorem compose_right_cancel {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {α β γ : C} (h : A.compose α β = A.compose α γ) : β = γ := by
  have h' : Cx.amplitude (A.compose α β) = Cx.amplitude (A.compose α γ) := by
    rw [h]
  rw [Cx.comp_rule, Cx.comp_rule] at h'
  exact Cx.amplitude_injective (mul_left_cancel₀ (M₀ := ℂ) (amplitude_ne_zero α) h')

/-- **G35a-2（W1，A 档）**：左消去律。
    `α∘β = γ∘β ⟹ α = γ`。

    机制：`amp α * amp β = amp γ * amp β`，再对 `amp β ≠ 0` 右消去，
    最后用 `amplitude_injective`。同样不需要交换性。 -/
theorem compose_left_cancel {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {α β γ : C} (h : A.compose α β = A.compose γ β) : α = γ := by
  have h' : Cx.amplitude (A.compose α β) = Cx.amplitude (A.compose γ β) := by
    rw [h]
  rw [Cx.comp_rule, Cx.comp_rule] at h'
  exact Cx.amplitude_injective (mul_right_cancel₀ (M₀ := ℂ) (amplitude_ne_zero β) h')

/-! ============================================================================
    §2. G35b：幂等元 = 双边单位元
   ============================================================================ -/

/-- **G35b-1（W1，A 档）**：幂等元的振幅必为 1。

    由 `e∘e = e` 得 `amp e = amp e * amp e`；`amp e ≠ 0` 可消去。 -/
theorem amplitude_eq_one_of_idempotent {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {e : C} (he : A.compose e e = e) : Cx.amplitude e = 1 := by
  have h1 : Cx.amplitude e = Cx.amplitude e * Cx.amplitude e := by
    have h := Cx.comp_rule e e
    rwa [he] at h
  have h2 : Cx.amplitude e * 1 = Cx.amplitude e * Cx.amplitude e := by
    rw [mul_one]
    exact h1
  exact (mul_left_cancel₀ (amplitude_ne_zero e) h2).symm

/-- **G35b-2（W1，A 档）**：幂等元是左单位元。
    `e∘e = e ⟹ e∘α = α`。

    机制：`amp (e∘α) = amp e * amp α = 1 * amp α = amp α`，
    再由 `amplitude_injective`。**这条把「幂等」升级为「左恒等」。** -/
theorem compose_idempotent_eq_left {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {e : C} (he : A.compose e e = e) (α : C) : A.compose e α = α := by
  apply Cx.amplitude_injective
  rw [Cx.comp_rule, amplitude_eq_one_of_idempotent he, one_mul]

/-- **G35b-3（W1，A 档）**：幂等元是右单位元。
    `e∘e = e ⟹ α∘e = α`。机制与上一条对称：
    `amp (α∘e) = amp α * amp e = amp α * 1 = amp α`。 -/
theorem compose_idempotent_eq_right {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {e : C} (he : A.compose e e = e) (α : C) : A.compose α e = α := by
  apply Cx.amplitude_injective
  rw [Cx.comp_rule, amplitude_eq_one_of_idempotent he, mul_one]

/-- **G35b-4（W1，A 档）**：幂等元至多一个（任意两个幂等元相等）。 -/
theorem idempotent_unique {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {e f : C} (he : A.compose e e = e) (hf : A.compose f f = f) : e = f := by
  apply Cx.amplitude_injective
  rw [amplitude_eq_one_of_idempotent he, amplitude_eq_one_of_idempotent hf]

/-- **G35b-5（W1，A 档）**：存在幂等元 ⇒ 存在右作用元。
    这是 G5「`no_layer_when_idempotent`」的结构性解释：
    幂等元本身就是右单位元，故与「无右作用元」直接冲突。 -/
theorem exists_right_id_of_idempotent {M C : Type*} [A : AxiomA M C]
    {e : C} (he : A.compose e e = e) : ∃ x y : C, A.compose x y = x :=
  ⟨e, e, he⟩

/-! ============================================================================
    §3. G35c：有限载体 ⇒ 双边单位元 ⇒ 无因果层
   ============================================================================ -/

/-- **G35c-1（W1，A 档）**：有限载体 + `AxiomC` ⇒ 存在**双边单位元**。

    证明（经典「有限可消幺半群是群」的弱形式）：
    1. 取任意 a，`x ↦ a∘x` 由右消去律单射；有限 ⇒ 满射
       （`Finite.injective_iff_surjective`）；取 `e` 使 `a∘e = a`。
    2. 由结合律 `a∘(e∘b) = (a∘e)∘b = a∘b`，右消去得 `e∘b = b`（左单位元）。
    3. 对称地取右单位元 `f`（`x ↦ x∘a` 单射 ⇒ 满射），并 `e = e∘f = f`。
    只需 `Fintype` + `Nonempty`，不需要 `Group` 类型类。 -/
theorem exists_identity_of_fintype {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    [Fintype C] [Nonempty C] :
    ∃ e : C, (∀ b : C, A.compose e b = b) ∧ (∀ b : C, A.compose b e = b) := by
  -- 左单位元
  have hLeft : ∃ e : C, ∀ b : C, A.compose e b = b := by
    let a : C := Classical.arbitrary C
    have hinj : Function.Injective (fun x : C => A.compose a x) := by
      intro x y hxy
      exact compose_right_cancel hxy
    have hsurj : Function.Surjective (fun x : C => A.compose a x) :=
      Finite.injective_iff_surjective.mp hinj
    obtain ⟨e, he⟩ := hsurj a
    have he' : A.compose a e = a := he
    refine ⟨e, fun b => ?_⟩
    have h1 : A.compose a (A.compose e b) = A.compose a b := by
      rw [← A.compose_assoc, he']
    exact compose_right_cancel h1
  obtain ⟨e, he⟩ := hLeft
  refine ⟨e, he, fun b => ?_⟩
  -- 右单位元 f，再证 e = f
  let a : C := Classical.arbitrary C
  have hinj : Function.Injective (fun x : C => A.compose x a) := by
    intro x y hxy
    exact compose_left_cancel hxy
  have hsurj : Function.Surjective (fun x : C => A.compose x a) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨f, hf⟩ := hsurj a
  have hf' : A.compose f a = a := hf
  have hfright : ∀ b : C, A.compose b f = b := by
    intro b
    have h1 : A.compose (A.compose b f) a = A.compose b a := by
      rw [A.compose_assoc, hf']
    exact compose_left_cancel h1
  have heq : e = f := by
    have h1 : A.compose e f = f := he f
    have h2 : A.compose e f = e := hfright e
    exact h2.symm.trans h1
  rw [heq]
  exact hfright b

/-- **G35c-2（W1，A 档）**：有限载体 + `AxiomC` ⇒ 无右作用元不成立。

    即 G34-pre 的前件为假：有限模型上不存在相容严格偏序。
    机制：双边单位元 e 满足 `e∘e = e`，直接违反「∀x y, x∘y ≠ x」。
    这与 G7（有限半群必有幂等元）是**两条独立的论证**：本条只经
    `AxiomC` 的消去律与有限性。 -/
theorem not_no_right_id_of_fintype {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    [Fintype C] [Nonempty C] :
    ¬ (∀ x y : C, A.compose x y ≠ x) := by
  intro h
  obtain ⟨e, -, hright⟩ := exists_identity_of_fintype (A := A) (Cx := Cx)
  exact h e e (hright e)

/-! ============================================================================
    §4. G35d：有限载体 ⇒ 振幅必为单位根（任意有限载体，不只是 Bool）
   ============================================================================ -/

/-- 幂的递归定义：以 `e` 为起点，逐次右乘 `α`。
    这是纯定义的包装（不是公设），用于在 `C` 内部做鸽笼论证。 -/
def compPow {M C : Type*} (A : AxiomA M C) (e α : C) : ℕ → C
  | 0 => e
  | n + 1 => A.compose (compPow A e α n) α

/-- **G35d-1（W1，A 档）**：`e` 幂等时，`compPow e α n` 的振幅是 `amp α ^ n`。 -/
theorem amplitude_compPow {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {e α : C} (he : A.compose e e = e) (n : ℕ) :
    Cx.amplitude (compPow A e α n) = Cx.amplitude α ^ n := by
  induction n with
  | zero => simp [compPow, amplitude_eq_one_of_idempotent he]
  | succ n ih =>
      rw [compPow, Cx.comp_rule, ih, pow_succ]

/-- **G35d-2（W1，A 档）**：复数幂非零（振幅幂不退化）。 -/
theorem amp_pow_ne_zero {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    (α : C) (n : ℕ) : Cx.amplitude α ^ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      exact mul_ne_zero ih (amplitude_ne_zero α)

/-- **G35d-3（W1，A 档）**：有限载体上 `compPow` 序列必有重复。
    鸽笼：`ℕ → C` 的前 `|C| + 1` 项不可能两两不同。 -/
theorem exists_compPow_repeat {M C : Type*} [A : AxiomA M C]
    [Fintype C] [Nonempty C] (e α : C) :
    ∃ i j : ℕ, i < j ∧ compPow A e α i = compPow A e α j := by
  by_contra h
  push_neg at h
  let f : Fin (Fintype.card C + 1) → C := fun k => compPow A e α k
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h a b hlt hab
    · exact h b a hgt hab.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- **G35d-4（W1，A 档）**：有限载体 + `AxiomC` ⇒ 每个振幅都是单位根
    （存在 `n > 0` 使 `amplitude α ^ n = 1`）。

    证明：取双边单位元 e（G35c-1），在 `compPow e α` 上做鸽笼，
    得 `i < j` 且 `α^i = α^j`（在 C 中）；取振幅得
    `amp α ^ i = amp α ^ j`。写 `j = i + (j - i)` 并用 `pow_add`，
    对非零的 `amp α ^ i` 消去，得 `amp α ^ (j - i) = 1`。

    这把 §19.4 的「一般 n 有限载体版本（`ZMod n`）」升级为
    **任意有限载体**，且不需要 `ZMod` 的代数塔（绕开 §18.5 阻塞）。 -/
theorem amplitude_is_root_of_unity_of_fintype {M C : Type*}
    [A : AxiomA M C] [Cx : AxiomC M C] [Fintype C] [Nonempty C] (α : C) :
    ∃ n : ℕ, 0 < n ∧ Cx.amplitude α ^ n = 1 := by
  obtain ⟨e, -, hright⟩ := exists_identity_of_fintype (A := A) (Cx := Cx)
  have he : A.compose e e = e := hright e
  obtain ⟨i, j, hij, heq⟩ := exists_compPow_repeat (A := A) (e := e) (α := α)
  have hampi : Cx.amplitude α ^ i = Cx.amplitude (compPow A e α i) :=
    (amplitude_compPow (A := A) (Cx := Cx) (e := e) (α := α) he i).symm
  have hampj : Cx.amplitude α ^ j = Cx.amplitude (compPow A e α j) :=
    (amplitude_compPow (A := A) (Cx := Cx) (e := e) (α := α) he j).symm
  have hpow : Cx.amplitude α ^ i = Cx.amplitude α ^ j := by
    rw [hampi, hampj, heq]
  have hji : j = i + (j - i) := (Nat.add_sub_of_le (Nat.le_of_lt hij)).symm
  have hsplit : Cx.amplitude α ^ j = Cx.amplitude α ^ i * Cx.amplitude α ^ (j - i) := by
    have hpa := pow_add (Cx.amplitude α) i (j - i)
    rwa [← hji] at hpa
  have hzero : Cx.amplitude α ^ i ≠ 0 := amp_pow_ne_zero α i
  have hgoal : Cx.amplitude α ^ (j - i) = 1 := by
    have h1 : Cx.amplitude α ^ i * 1 = Cx.amplitude α ^ i * Cx.amplitude α ^ (j - i) := by
      rw [mul_one, ← hsplit, hpow]
    exact (mul_left_cancel₀ (M₀ := ℂ) hzero h1).symm
  exact ⟨j - i, Nat.sub_pos_of_lt hij, hgoal⟩

/-- **G35d-5（W1，A 档）**：本模块的结构总结（有限载体 + `AxiomC`）。
    · 存在双边单位元；
    · 无右作用元不成立（⇒ 因果层不可能）；
    · 每个振幅都是单位根。 -/
theorem fintype_amplitude_structure {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    [Fintype C] [Nonempty C] :
    (∃ e : C, (∀ b : C, A.compose e b = b) ∧ (∀ b : C, A.compose b e = b)) ∧
    (¬ ∀ x y : C, A.compose x y ≠ x) ∧
    (∀ α : C, ∃ n : ℕ, 0 < n ∧ Cx.amplitude α ^ n = 1) :=
  ⟨exists_identity_of_fintype (A := A) (Cx := Cx),
    not_no_right_id_of_fintype (A := A) (Cx := Cx),
    fun α => amplitude_is_root_of_unity_of_fintype (A := A) (Cx := Cx) α⟩

/-! ============================================================================
    §5. G36：振幅守恒映射的刚性（不存在非平凡粗粒化）
   ============================================================================ -/

/-- **G36a（W1，A 档）**：若 `π : C → C'` 把源振幅因子化到目标振幅
    （`amp' (π α) = amp α`），则 `π` 必为单射。

    机制：`π α = π β ⟹ amp'(π α) = amp'(π β) ⟹ amp α = amp β
    ⟹ α = β`（源振幅单射）。不要求 `π` 保 `compose`。 -/
theorem amplitude_preserving_map_injective {M C M' C' : Type*}
    [A : AxiomA M C] [Cx : AxiomC M C] [A' : AxiomA M' C'] [Cx' : AxiomC M' C']
    (π : C → C') (h : ∀ α : C, Cx'.amplitude (π α) = Cx.amplitude α) :
    Function.Injective π := by
  intro α β hab
  apply Cx.amplitude_injective
  rw [← h α, ← h β, hab]

/-- **G36b（W1，A 档）**：振幅守恒且满射的映射必为双射。

    即：**不存在把两个不同振幅标签合并成一个的满射粗粒化。**
    这给「RG 流保持振幅标注 ⇒ 无自由度」一个精确形式：任何
    保持振幅的商映射都退化为重标号（双射），不能真正减少状态数。 -/
theorem amplitude_preserving_surjective_bijective {M C M' C' : Type*}
    [A : AxiomA M C] [Cx : AxiomC M C] [A' : AxiomA M' C'] [Cx' : AxiomC M' C']
    (π : C → C') (h : ∀ α : C, Cx'.amplitude (π α) = Cx.amplitude α)
    (hsurj : Function.Surjective π) : Function.Bijective π :=
  ⟨amplitude_preserving_map_injective π h, hsurj⟩

/-- **G36c（W1，A 档）**：粗粒化刚性的否定形态——
    不存在两个不同元素被同一振幅守恒商映射合并。 -/
theorem no_amplitude_merging {M C M' C' : Type*}
    [A : AxiomA M C] [Cx : AxiomC M C] [A' : AxiomA M' C'] [Cx' : AxiomC M' C']
    (π : C → C') (h : ∀ α : C, Cx'.amplitude (π α) = Cx.amplitude α)
    {α β : C} (hne : α ≠ β) : π α ≠ π β := by
  intro hEq
  exact hne (amplitude_preserving_map_injective π h hEq)

end CSQIT_V1Bridge
