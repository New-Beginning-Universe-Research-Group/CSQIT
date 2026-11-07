/-
================================================================================
CSQIT_V1Bridge — 第十轮：有限载体上的振幅/因果分离（G33）
模块: CSQIT_V1Bridge.FiniteSeparation
版本: v0.1.0（2026-11-08）
================================================================================

登记缺口（BOUNDARIES §17.5 第 3 条 / 22 号 §8 Q4）：
  G7 证明了「有限载体不能承载因果-振幅层」，但当时没有给出
  **有限载体上 AxiomC 本身可否非空** 的例子。若不可非空，则 G7
  只是空洞的真；若可非空，它才真正把「振幅层」与「因果层」分开。

本模块构造最小有限模型：
  C = Bool（两个元素），compose = 异或，
  input ≡ []，output ≡ ()，amplitude(false) = 1，amplitude(true) = -1。
则 AxiomA 成立；AxiomC 亦成立（单位模、乘法性、单射）。
振幅取值是二次单位根，故「参数必为单位根」在此具体化。

于是同一有限载体上：
  · 振幅层存在（G33b/c）；
  · 因果层不可能（G33d，引用 G7 的 `no_layer_of_fintype`）。
两条合并即为「V1 振幅层」与「V1 因果层」逻辑独立的 A 档证据。

实现说明：不使用 `ZMod` / `CircleAddChar`。后者的导入会触发
Mathlib 代数塔的大规模重编译（在本机 WSL + /mnt/d 上单模块超过
30 分钟未完成，见 BOUNDARIES §18.5 工具层记录）。`Bool` 版本只依赖
既有已编译的 `Complex`，所有证明由 `cases` + `norm_num` 完成。

判定档位：A 档（可证，无新增公设）。
纪律：零新增 axiom、零 sorry；不修改既有文件。
================================================================================ -/

import CSQIT_V1Bridge.CausalLayerSharpening

namespace CSQIT_V1Bridge

open CSQIT_W1.CompilerAxioms
open CSQIT_W1.Foundation

/-! ============================================================================
    §1. G33a：`Bool` 上的 AxiomA（合成 = 异或）
   ============================================================================ -/

/-- `Bool` 上的合成：异或。 -/
def boolCompose (a b : Bool) : Bool := xor a b

/-- **G33a（W1，A 档）**：`Bool` 配异或满足 `AxiomA`。

    `input`/`output` 取常值；结合律由 `Bool` 的有限情形直接验证。 -/
instance boolAxiomA : AxiomA Unit Bool where
  input := fun _ => []
  output := fun _ => ()
  input_nodup := by intro _; simp
  compose := boolCompose
  compose_input := by intro _ _; simp
  compose_output := by intro _ _; simp
  compose_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-! ============================================================================
    §2. G33b：`Bool` 上的 AxiomC（二次单位根振幅）
   ============================================================================ -/

/-- 振幅：`false ↦ 1`，`true ↦ -1`。 -/
def boolAmplitude : Bool → ℂ
  | false => 1
  | true => -1

/-- **G33b（W1，A 档）**：`Bool` 上存在满足 `AxiomC` 的振幅。

    单位模、乘法性、单射三者都由两个元素上的直接计算得到。 -/
instance boolAxiomC : AxiomC Unit Bool where
  amplitude := boolAmplitude
  norm_one := by
    intro k
    cases k <;> simp [boolAmplitude, Complex.normSq_apply] <;> norm_num
  comp_rule := by
    intro a b
    change boolAmplitude (boolCompose a b) = boolAmplitude a * boolAmplitude b
    cases a <;> cases b <;> norm_num [boolCompose, boolAmplitude]
  amplitude_injective := by
    intro a b h
    cases a <;> cases b <;> simp [boolAmplitude] at h ⊢ <;> norm_num at h

/-- **G33c（W1，A 档）**：有限载体上的振幅必为单位根（此处为二次）。

    与 G19 对照：G19 说无限且无右作用元的模型上振幅不能是有限阶根；
    有限载体上则只能是有限阶根。 -/
theorem bool_amplitude_pow_two (k : Bool) : boolAmplitude k ^ 2 = 1 := by
  cases k <;> norm_num [boolAmplitude]

/-! ============================================================================
    §3. G33d：同一有限载体上没有因果层
   ============================================================================ -/

/-- **G33d（W1，A 档）**：`Bool`（有限载体）不承载 V1 因果-振幅层。

    直接引用 G7 的 `no_layer_of_fintype`。 -/
theorem bool_no_causal_layer : V1CausalAmplitudeLayer (M := Unit) (C := Bool) → False :=
  no_layer_of_fintype

/-- **G33e（W1，A 档）**：振幅层与因果层逻辑独立。

    在同一个有限载体 `Bool` 上：
      · 振幅存在，且单射、单位模、为二次单位根；
      · 因果层不存在。
    因此「V1 的振幅层」不蕴含「V1 的因果层」，G7 的限制不是空的。 -/
theorem amplitude_without_causality :
    (∀ k : Bool, boolAmplitude k ^ 2 = 1) ∧
    (V1CausalAmplitudeLayer (M := Unit) (C := Bool) → False) :=
  ⟨bool_amplitude_pow_two, bool_no_causal_layer⟩

end CSQIT_V1Bridge
