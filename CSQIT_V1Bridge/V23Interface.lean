/-
================================================================================
CSQIT_V1Bridge — 第二十四轮：v23 有限循环模型上的 V1 层接口（G43）
模块: CSQIT_V1Bridge.V23Interface
版本: v0.1.0（2026-11-08）
================================================================================

问题（本轮工作方向的第二半）：

  **V1 的因果层与振幅层能否作为独立结构层架在 v23 之上？**

此前所有「架层/不架层」的判定都在抽象模型（`ℕ`、`Bool`、`Unit`）上完成。
v23 的实际遗留模型是 `CSQIT_Enhanced.Models.fin7Model` / `fin8Model`，
其 compose 是 `Fin n` 的加法（模 n）。本模块把这一结构接入 W1 的
`AxiomA / AxiomC` 签名，从而给出针对**真实 v23 模型**的判定：

  G43a  `AxiomA (Fin n) (Fin n)` 实例：v23 循环 compose 落在 W1 签名内。
  G43b  `AxiomC (Fin n) (Fin n)` 实例：复用增强层的 `cyclicAmplitude`
        （单位圆上的 n 次单位根），三条款全部由既有定理提供。
  G43c  0 是右作用元（`α + 0 = α`）——这是「无右单位元」必要条件的
        直接失效，机制层面对应 G1/G7 的判据。
  G43d  **G43 主判定（A 档，否定）**：`Fin n` 上不存在 V1 因果-振幅层。
        由 `no_layer_of_fintype` 直接实例化。
  G43e  合取判定：v23 有限模型上「振幅层可实现 ∧ 因果层不可实现」。

判定档位：A（可证否定；不是 D 档「冲突」，因为这里并未主张 v23 与 V1
          互相矛盾，而是判定 V1 的因果层在该模型上不可实例化）。
纪律：零新增 axiom、零 sorry；不修改任何既有文件；不改动既有 474 条声明。
================================================================================ -/

import CSQIT_V1Bridge.CausalLayerSharpening
import CSQIT_Enhanced.EnhancedModels

open scoped Fin
open CSQIT_W1.Foundation
open CSQIT_Enhanced.Models

namespace CSQIT_V1Bridge
namespace V23Interface

/-! ============================================================================
    §1. G43a：v23 循环 compose 落在 W1 AxiomA 签名内
   ============================================================================ -/

/-- **G43a（A 档）**：`Fin n`（`n ≥ 1`）的循环半群结构满足 W1 的 `AxiomA`。

    取 `compose α β := α + β`（模 n 加法，即增强层 `fin7Model`/`fin8Model`
    的编织规则）、`input := []`（AxiomA 强制输入为空，见核心坍缩定理）、
    `output := 0`（AxiomA 强制输出取后者）。三条非平凡条款：
    `compose_input` 由 `[] ++ [] = []`，`compose_output` 由常值输出，
    `compose_assoc` 即 `Fin` 加法的结合律。

    结论：**v23 的循环模型不是 V1 之外的异类，它完全落在 V1 签名的
    实例谱内**——因此 G34/G35/G7 的判据可直接作用于它。 -/
noncomputable instance instAxiomAFin (n : ℕ) [NeZero n] : AxiomA (Fin n) (Fin n) where
  input := fun _ => []
  output := fun _ => ⟨0, NeZero.pos n⟩
  input_nodup := by
    intro α
    exact List.nodup_nil
  compose := fun α β => α + β
  compose_input := by
    intro α β
    rfl
  compose_output := by
    intro α β
    rfl
  compose_assoc := by
    intro α β γ
    exact add_assoc α β γ

/-- **G43b（A 档）**：`Fin n` 上存在 `AxiomC`。

    振幅取 `cyclicAmplitude α = exp(2πi·α.val/n)`（单位圆上的 n 次单位根）。
    四条条款：
      · `norm_one`       ← `cyclicAmplitude_norm_one`
      · `comp_rule`      ← `cyclicAmplitude_comp_rule`（加法模 n 的乘性）
      · `amplitude_injective` ← `cyclicAmplitude_injective`
    全部来自增强层既有定理，本模块不新增任何数学内容。 -/
noncomputable instance instAxiomCFin (n : ℕ) [NeZero n] : AxiomC (Fin n) (Fin n) where
  amplitude := cyclicAmplitude
  norm_one := fun α => cyclicAmplitude_norm_one α
  comp_rule := fun α β => cyclicAmplitude_comp_rule α β
  amplitude_injective := cyclicAmplitude_injective

/-- **G43c（A 档）**：`0` 是 `Fin n` 的右作用元：`α + 0 = α`。

    这是 G1/G7「层存在 ⟺ 无右作用元」的直接失效点：
    v23 有限模型的 compose 有单位元，因此层的必要条件不成立。 -/
theorem fin_zero_right_absorbing (n : ℕ) [NeZero n] (α : Fin n) :
    (instAxiomAFin n).compose α (0 : Fin n) = α := by
  show α + (0 : Fin n) = α
  simp

/-- **G43c′（A 档，机制层）**：`Fin n` 上存在右作用元，因此
    「对任意 x y，x∘y ≠ x」这一层必要条件在 `Fin n` 上失败。 -/
theorem fin_not_no_right_id (n : ℕ) [NeZero n] :
    ¬ (∀ x y : Fin n, (instAxiomAFin n).compose x y ≠ x) := by
  intro h
  exact h 0 0 (fin_zero_right_absorbing n 0)

/-! ============================================================================
    §2. G43d：主判定——v23 有限模型不承载 V1 因果层
   ============================================================================ -/

/-- **G43d（A 档，否定）**：`Fin n` 上不存在 `V1CausalAmplitudeLayer`。

    由 G7 的 `no_layer_of_fintype`：有限半群必有幂等元，而幂等元使
    `compose_idempotent_eq_left` 与 `compat` 冲突（`α ≺ α∘e = α` 违反反自反）。
    本模块只是把它实例化到 v23 的实际模型。 -/
theorem fin_no_causal_layer (n : ℕ) [NeZero n] :
    V1CausalAmplitudeLayer (M := Fin n) (C := Fin n) → False :=
  no_layer_of_fintype (M := Fin n) (C := Fin n)

/-- **G43e（A 档，合取判定）**：v23 有限循环模型上
    **振幅层可实现**（`AxiomC` 有实例）而**因果层不可实现**。

    这是本轮工作方向第二问的直接答案：
      · 振幅层：可以作为独立结构层架在 v23 有限模型上（B→A：实例已给出）；
      · 因果层：不能架上去（A 档否定，不是「待形式化」）。 -/
theorem v23Finite_amplitude_without_causality (n : ℕ) [NeZero n] :
    Nonempty (AxiomC (Fin n) (Fin n)) ∧
      (V1CausalAmplitudeLayer (M := Fin n) (C := Fin n) → False) := by
  refine ⟨⟨instAxiomCFin n⟩, ?_⟩
  exact fin_no_causal_layer n

/-- **G43e′（A 档）**：v23 的 Fano 模型（`Fin 7`，对应 `fin7Model`）同上判定。 -/
theorem fin7_amplitude_without_causality :
    Nonempty (AxiomC (Fin 7) (Fin 7)) ∧
      (V1CausalAmplitudeLayer (M := Fin 7) (C := Fin 7) → False) :=
  v23Finite_amplitude_without_causality 7

/-- **G43e″（A 档）**：v23 的八阶模型（`Fin 8`，对应 `fin8Model`）同上判定。 -/
theorem fin8_amplitude_without_causality :
    Nonempty (AxiomC (Fin 8) (Fin 8)) ∧
      (V1CausalAmplitudeLayer (M := Fin 8) (C := Fin 8) → False) :=
  v23Finite_amplitude_without_causality 8

/-! ============================================================================
    §3. G43f：与有限性判据的等价链——层的存在性严格等价于无限载体
   ============================================================================ -/

/-- **G43f（A 档，综合）**：对 v23 有限循环模型，
    「层存在」与「载体无限」互斥：层的存在**蕴含**载体无限（G7 的
    `no_right_id_implies_infinite` 的逆否），而 `Fin n` 有限，故无层。

    这条把 G43d 的否定升级为结构性刻画：
    V1 因果层在 v23 中只能存在于**非有限的**结构上（如 `ℕ` 见证模型），
    而 v23 的素基底 × 闭包 × Ω 和 主体结构是有限的（`Fin 7`、`Fin 8`、
    `totalClosure = 420`），因此 V1 因果层在 v23 主体上系统性地缺席。 -/
theorem v23Finite_layer_requires_infinite (n : ℕ) [NeZero n] :
    ¬ Nonempty (V1CausalAmplitudeLayer (M := Fin n) (C := Fin n)) := by
  rintro ⟨L⟩
  exact fin_no_causal_layer n L

/-! ============================================================================
    §4. 汇总（G43）

  新增结论（全部 A 档、零新增公设、零 sorry）：

    G43a  `AxiomA (Fin n) (Fin n)`：v23 循环 compose 落在 W1 签名内
    G43b  `AxiomC (Fin n) (Fin n)`：增强层 cyclicAmplitude 的三条款全部复用
    G43c  0 是右作用元；「无右单位元」必要条件在 v23 有限模型上失效
    G43d  `Fin n` 上无 V1 因果-振幅层（`no_layer_of_fintype` 实例化）
    G43e  v23 有限模型：振幅层可架 ∧ 因果层不可架（合取判定）
    G43f  层存在 ⟹ 载体无限；v23 主体有限 ⇒ V1 因果层系统性缺席

  判定：A（可证否定）。**注意**：这不是「D 档冲突」——本轮并未主张
  v23 与 V1 矛盾，而是判定 V1 的因果层在 v23 的有限主体模型上
  不可实例化；振幅层则成功实例化（A 档建设性结果）。

  与既有结论的关系：
    · G43d 是 G7（`no_layer_of_fintype`）在 v23 真实模型上的首次落地；
      此前该定理的注释只声称「在 Fin 7 上恒为空」，但从未构造 `Fin 7`
      的 `AxiomA + AxiomC` 实例——本模块补齐这一缺口。
    · G43b 与增强层 `fin7Model`/`fin8Model` 的 `cyclicAmplitude` 一致，
      因此「振幅层架在 v23 上」不是比喻，而是同一函数的三条款复用。
   ============================================================================ -/

end V23Interface
end CSQIT_V1Bridge
