/- ================================================================================
CSQIT — 熵-能量对应（第一阶段）：相位旋转 = 保振幅演化
文件: CSQIT_EnergyFrequency/EnergyFrequency.lean
日期: 2026-12-23

================================================================================
定位与动机
================================================================================

背景（P-09 账本备注，2026-12-23）：能量 = 频率（E = hν）是保振幅演化
（相位旋转不改模长），而 G12/P-08 已证振幅层无非平凡保振幅演化——
框架预言频率不能住在振幅层，任何物理频率必为涌现。

DerivedLaws/Thermodynamics/FirstLaw.lean 中「熵-能量对应关系」标注为
待建立的 W2 缺口。本文件补上该缺口的第一块 W1 基石：

  1. `PhaseRotation`：相位旋转的定义——一个自映射 f，把每个规则的
     振幅乘以同一个单位复数 u（模长 1）。
  2. `phaseRotation_norm_preserved`：相位旋转保持振幅模长（W1）——
     「能量 = 频率」的演化不改变概率，正是保振幅演化。
  3. `phaseRotation_injective`：相位旋转是单射（W1）。
  4. `realized_phaseRotation_amplitude`：**关键定理**——若相位旋转由
     组合实现（f α = compose α β），则相位因子 u 必为某规则的振幅
     （u = amplitude β）。**频率若在框架内实现，其值必是振幅层的
     一个规则振幅——频率不是独立于振幅层的新对象**。
  5. `emergentFreq`：涌现频率的最小构造——在因果序上，涌现频率
     = 因果熵（复用 ScaleEntropy），沿因果序严格递增。频率住在
     层级结构里，不住在振幅层里。

诚实边界：E = hν 的物理量纲换算（ℏ）未形式化；「涌现频率 = 因果熵」
是 W2/W3 诠释。本文件只落 W1 可达的部分。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Complex.Basic
import CSQIT_W1.Foundation
import CSQIT_ScaleEntropy.ScaleEntropy

namespace CSQIT.EnergyFrequency

open CSQIT.ScaleEntropy CSQIT_W1.Foundation

/-! ## 1. 相位旋转的定义 -/

/-- **相位旋转**：自映射 `f : C → C`，把每个规则的振幅乘以同一个
    单位复数 `u`（`normSq u = 1`）。物理上这就是「能量 = 频率」的
    演化：乘以相位因子 `e^{iθ}`，不改概率。 -/
def PhaseRotation {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    (f : C → C) (u : ℂ) (hu : Complex.normSq u = 1) : Prop :=
  ∀ α, Cx.amplitude (f α) = u * Cx.amplitude α

/-! ## 2. 相位旋转保持振幅模长（W1） -/

/-- **相位旋转保持振幅模长（W1）**：`normSq (amplitude (f α)) =
    normSq (amplitude α)`。相位旋转正是保振幅演化——「能量 = 频率」
    的演化不改变概率权重。这与 G12/P-08 的张力所在：保振幅演化
    在振幅层被禁，故频率必为涌现（见第 4 节）。 -/
theorem phaseRotation_norm_preserved {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {f : C → C} {u : ℂ} (hu : Complex.normSq u = 1)
    (h : PhaseRotation (M := M) (C := C) (A := A) (Cx := Cx) f u hu) (α : C) :
    Complex.normSq (Cx.amplitude (f α)) = Complex.normSq (Cx.amplitude α) := by
  rw [h α, Complex.normSq_mul, hu, one_mul]

/-! ## 3. 相位旋转是单射（W1） -/

/-- **相位旋转单射（W1）**：振幅单射（AxiomC）+ 单位因子消去
    ⇒ f 单射。相位旋转不丢失规则身份。 -/
theorem phaseRotation_injective {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {f : C → C} {u : ℂ} (hu : Complex.normSq u = 1)
    (h : PhaseRotation (M := M) (C := C) (A := A) (Cx := Cx) f u hu) : Function.Injective f := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu
    simp at hu
  intro α β hab
  apply Cx.amplitude_injective
  have h1 : u * Cx.amplitude α = u * Cx.amplitude β := by
    rw [← h α, ← h β, hab]
  exact mul_left_cancel₀ hu0 h1

/-! ## 4. 关键定理：被实现的相位旋转，其相位必为某规则的振幅 -/

/-- **被实现的相位旋转（W1）**：若相位旋转由组合实现——即存在 β 使
    `f α = compose α β` 对所有 α 成立——则相位因子 `u` 必为 β 的
    振幅：`u = amplitude β`。

    **解读**：在框架内，频率若要实现，只能以「某规则的振幅」的身份
    出现——频率不是独立于振幅层的新对象。结合 G12/P-08（振幅层
    无非平凡保振幅演化），框架预言：任何非平凡频率都不能住在
    振幅层，必为涌现（见第 5 节）。 -/
theorem realized_phaseRotation_amplitude {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    {f : C → C} {u : ℂ} {β : C}
    (hu : Complex.normSq u = 1) (h : PhaseRotation (M := M) (C := C) (A := A) (Cx := Cx) f u hu)
    (hreal : ∀ α, f α = A.compose α β) :
    u = Cx.amplitude β := by
  -- 取任意 α：u * amp α = amp (compose α β) = amp α * amp β
  have hα : ∀ α, u * Cx.amplitude α = Cx.amplitude α * Cx.amplitude β := by
    intro α
    rw [← h α, hreal α]
    exact Cx.comp_rule α β
  -- 振幅非零（模长 1）
  have hnz : ∀ α, Cx.amplitude α ≠ 0 := by
    intro α h0
    have := Cx.norm_one α
    rw [h0] at this
    simp at this
  -- 消去 amp α
  have hcomm : ∀ α, Cx.amplitude α * u = Cx.amplitude α * Cx.amplitude β := by
    intro α; rw [mul_comm, hα α]
  have hcancel : ∀ α : C, u = Cx.amplitude β := by
    intro α
    exact mul_left_cancel₀ (hnz α) (hcomm α)
  -- 取任意一个 α（载体非空由 β ∈ C 保证）
  exact hcancel β

/-! ## 5. 涌现频率的最小构造：频率住在层级，不住在振幅层 -/

/-- **涌现频率（最小构造，W1）**：在因果序上，涌现频率 = 因果熵
    （ScaleEntropy 的定义）。物理诠释（W2/W3）：每层一台钟，钟速
    = 该事件的因果熵——频率住在层级结构里，不住在振幅层里。
    这与 G12/P-08 相容：振幅层冻结，节拍只能从层级长出来。 -/
noncomputable def emergentFreq {M : Type*} [Preorder M] [Fintype M] : M → ℕ :=
  causalEntropy

/-- 涌现频率沿因果序严格递增（W1，复用 ScaleEntropy 桥 1）：
    越往上层级的钟走得越快——「层级稳定 = 频率有隙」的结构面。 -/
theorem emergentFreq_strictMono {M : Type*} [Preorder M] [Fintype M] {x y : M}
    (h : y < x) : emergentFreq y < emergentFreq x :=
  causalEntropy_strictMono h

/-- 涌现频率为零 ⟺ 极小元（W1，P-09 结构判据的频率版）：
    绝对零度（基底层）是唯一「钟停」的地方。 -/
theorem emergentFreq_zero_iff_minimal {M : Type*} [Preorder M] [Fintype M] {x : M} :
    emergentFreq x = 0 ↔ ∀ y : M, ¬ (y < x) :=
  causalEntropy_zero_iff_minimal

end CSQIT.EnergyFrequency
