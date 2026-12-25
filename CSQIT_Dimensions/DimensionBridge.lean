/-
  量纲化架桥（2026-12-25）：P-09 第一道关口的量纲面。

  目标：把 ℏ 的抽象换算升级为带量纲的形式化——k_B 与单位制换算常数
  作为显式假设进入，物理读数（能量、频率、温度）获得量纲指派。

  分档（诚实边界）：
  · 阶段 A 维度代数：W1——四基量上的自由交换群，纯代数。
  · 阶段 B 单位制：W2——换算常数非零/为正是显式假设，不是定理。
  · 阶段 C 桥定理：W1（在显式假设下的条件性结论）。
  · 物理认定（「温度=因果熵」的物理学解读、SI 数值标定）：W2/W3，
    本模块不声称。量纲代数是自足构造，不声称覆盖全部物理量纲。

  零新增 axiom、零 sorry；公理审计仅标准三公理或更少。
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy
import CSQIT_EnergyFrequency.EnergyFrequency
import CSQIT_EntropyEnergy.EntropyEnergy
import CSQIT_Temperature.Temperature

namespace CSQIT.Dimensions

open CSQIT.ScaleEntropy CSQIT.EnergyFrequency CSQIT.EntropyEnergy CSQIT.Temperature

/-! ## 阶段 A：维度代数（W1） -/

/-- **基量（W1）**：四个独立量纲基——质量、长度、时间、温度。

物理诠释（W3）：SI 基本量纲的最小子集，足以承载能量-频率-温度桥。 -/
inductive BaseQty where
  | mass | length | time | temperature
  deriving DecidableEq, Fintype, BEq

/-- **量纲（W1）**：基量上的整指数向量——量纲乘除即指数加减。 -/
abbrev Dim := BaseQty →₀ ℤ

/-- **基量纲嵌入（W1）**：基量 q 的 n 次幂的量纲。 -/
noncomputable def dimOf (q : BaseQty) (n : ℤ) : Dim := Finsupp.single q n

/-- **量纲乘法（W1）**：指数相加。 -/
noncomputable def dimMul (d e : Dim) : Dim := d + e

/-- **量纲除法（W1）**：指数相减。 -/
noncomputable def dimDiv (d e : Dim) : Dim := d - e

/-- **量纲逆（W1）**：指数取反。 -/
noncomputable def dimInv (d : Dim) : Dim := -d

/-- 量纲乘法交换（W1）。 -/
theorem dim_mul_comm (d e : Dim) : dimMul d e = dimMul e d := add_comm _ _

/-- 量纲乘法结合（W1）。 -/
theorem dim_mul_assoc (d e f : Dim) : dimMul d e + f = d + dimMul e f := add_assoc _ _ _

/-- 量纲除法 = 乘逆（W1）。 -/
theorem dim_div_eq_mul_inv (d e : Dim) : dimDiv d e = dimMul d (dimInv e) := by
  simp [dimDiv, dimMul, dimInv, sub_eq_add_neg]

/-! ### 常用量纲指派 -/

/-- **作用量量纲（W1）**：mass¹·length²·time⁻¹（ℏ 的量纲）。 -/
noncomputable def dimAction : Dim :=
  dimOf BaseQty.mass 1 + dimOf BaseQty.length 2 + dimOf BaseQty.time (-1)

/-- **能量量纲（W1）**：mass¹·length²·time⁻²。 -/
noncomputable def dimEnergy : Dim :=
  dimOf BaseQty.mass 1 + dimOf BaseQty.length 2 + dimOf BaseQty.time (-2)

/-- **频率量纲（W1）**：time⁻¹。 -/
noncomputable def dimFreq : Dim := dimOf BaseQty.time (-1)

/-- **玻尔兹曼常数量纲（W1）**：energy/temperature =
    mass¹·length²·time⁻²·temperature⁻¹。 -/
noncomputable def dimKB : Dim :=
  dimOf BaseQty.mass 1 + dimOf BaseQty.length 2 + dimOf BaseQty.time (-2)
    + dimOf BaseQty.temperature (-1)

/-- **物理温度量纲（W1）**：energy / k_B 的量纲。 -/
noncomputable def dimTemperature : Dim := dimDiv dimEnergy dimKB

/-- **核心量纲恒等式（W1）**：能量 = 作用量 × 频率（E = ℏν 的量纲面）。 -/
theorem dimEnergy_eq_action_add_freq : dimEnergy = dimMul dimAction dimFreq := by
  ext q
  cases q <;>
    simp [dimEnergy, dimAction, dimFreq, dimMul, dimOf,
      Finsupp.add_apply]

/-- **作用量 = 能量 × 时间（W1）**。 -/
theorem dimAction_eq_energy_add_time :
    dimAction = dimEnergy + dimOf BaseQty.time 1 := by
  ext q
  cases q <;>
    simp [dimEnergy, dimAction, dimOf,
      Finsupp.add_apply]

/-- **作用量 = 能量 / 频率（W1）**。 -/
theorem dimAction_eq_energy_div_freq :
    dimAction = dimDiv dimEnergy dimFreq := by
  ext q
  cases q <;>
    simp [dimEnergy, dimAction, dimFreq, dimDiv, dimOf,
      Finsupp.add_apply]

/-- **k_B = 能量 / 温度（W1）**。 -/
theorem dimKB_eq_energy_div_temp :
    dimKB = dimDiv dimEnergy (dimOf BaseQty.temperature 1) := by
  ext q
  cases q <;>
    simp [dimEnergy, dimKB, dimDiv, dimOf,
      Finsupp.add_apply, Finsupp.sub_apply]

/-- **物理温度的量纲恰为温度基量（W1）**：能量除以 k_B，指数上
    恰好消去质量、长度、时间，只剩 temperature¹——量纲代数自洽。 -/
theorem dimTemperature_eq : dimTemperature = dimOf BaseQty.temperature 1 := by
  ext q
  cases q <;>
    simp [dimTemperature, dimEnergy, dimKB, dimDiv, dimOf]

/-! ## 阶段 B：单位制（W2——显式假设） -/

/-- **单位制（W2，显式假设）**：换算常数 ℏ 与 k_B 为正有理数。

物理诠释（W3）：SI 单位制下的约化普朗克常数与玻尔兹曼常数；
本模块只假设其为正，不声称任何 SI 数值标定。 -/
structure UnitSystem where
  hbar : ℚ
  kB : ℚ
  hbar_pos : 0 < hbar
  kB_pos : 0 < kB

/-- 换算常数非零（W1，由正性继承）。 -/
theorem UnitSystem.hbar_ne (u : UnitSystem) : u.hbar ≠ 0 := ne_of_gt u.hbar_pos

theorem UnitSystem.kB_ne (u : UnitSystem) : u.kB ≠ 0 := ne_of_gt u.kB_pos

/-! ## 阶段 C：物理读数桥（W1，在显式假设下） -/

variable {M : Type*} [Preorder M] [Fintype M]

/-- **物理频率读数（W1）**：换算读数的 ℚ 嵌入。

物理诠释（W3）：ν = 换算 ∘ 涌现频率，量纲为 time⁻¹。 -/
noncomputable def physFreq (r : Rescale) (x : M) : ℚ := (r.h (emergentFreq x) : ℚ)

/-- **物理能量读数（W1）**：E = ℏ·ν 的离散版——换算读数乘 ℏ。

物理诠释（W3）：量纲为 mass¹·length²·time⁻²（= dimAction + dimFreq，
见 dimEnergy_eq_action_add_freq）。 -/
noncomputable def physEnergy (u : UnitSystem) (r : Rescale) (x : M) : ℚ :=
  u.hbar * (r.h (emergentFreq x) : ℚ)

/-- **物理温度读数（W1）**：Θ = T / k_B——离散温度除以玻尔兹曼常数。

物理诠释（W3）：量纲为 temperature¹（见 dimTemperature_eq）；
「温度=因果熵」的物理认定仍为 W2/W3，本桥只接读数。 -/
noncomputable def physTemp (u : UnitSystem) (r : Rescale) (x y : M) : ℚ :=
  temp r x y / u.kB

/-- **ℏ 桥（W1）**：物理能量 = ℏ × 物理频率，逐点成立。 -/
theorem physEnergy_eq_hbar_mul_freq (u : UnitSystem) (r : Rescale) (x : M) :
    physEnergy u r x = u.hbar * physFreq r x := rfl

/-- **零频 ⟺ 极小元（W1）**：物理频率读数为零当且仅当无因果前驱。 -/
theorem physFreq_zero_iff_minimal (r : Rescale) {x : M} :
    physFreq r x = 0 ↔ ∀ y : M, ¬ (y < x) := by
  unfold physFreq
  rw [Nat.cast_eq_zero, rescale_zero_iff r]
  exact emergentFreq_zero_iff_minimal

/-- **零能 ⟺ 基底层（W1，带量纲版）**：物理能量读数为零当且仅当
    事件无因果前驱——零能只在基底层，ℏ 的非零性保证桥不塌缩。 -/
theorem physEnergy_zero_iff_minimal (u : UnitSystem) (r : Rescale) {x : M} :
    physEnergy u r x = 0 ↔ ∀ y : M, ¬ (y < x) := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 u.hbar_ne
    · have hc : physFreq r x = 0 := by
        unfold physFreq
        exact h2
      exact physFreq_zero_iff_minimal r |>.mp hc
  · intro h
    have hf : emergentFreq x = 0 := emergentFreq_zero_iff_minimal |>.mpr h
    unfold physEnergy
    rw [hf, r.zero, Nat.cast_zero, mul_zero]

/-- **正能（W1，带量纲版）**：非基底层事件的物理能量读数严格为正——
    ℏ 为正保证符号不翻转。 -/
theorem physEnergy_pos (u : UnitSystem) (r : Rescale) {x : M}
    (hx : ¬ ∀ y : M, ¬ (y < x)) : 0 < physEnergy u r x := by
  have hf : 0 < emergentFreq x := by
    by_contra hn
    have h0 : emergentFreq x = 0 := by omega
    exact hx (emergentFreq_zero_iff_minimal |>.mp h0)
  have hp : 0 < (r.h (emergentFreq x) : ℚ) := by
    have h1 := r.strict hf
    rw [r.zero] at h1
    exact Nat.cast_pos.mpr h1
  unfold physEnergy
  exact mul_pos u.hbar_pos hp

/-- **k_B 桥（W1）**：离散温度 = k_B × 物理温度——桥方程
    T = k_B·Θ 的离散版，k_B 非零保证可逆。 -/
theorem physTemp_mul_kB (u : UnitSystem) (r : Rescale) (x y : M) :
    physTemp u r x y * u.kB = temp r x y := by
  unfold physTemp
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ u.kB_ne, mul_one]

/-- **正物理温度（W1，第三定律结构面带量纲版）**：任何因果步的
    物理温度严格为正——绝对零度不能由一步因果攀爬达到。 -/
theorem physTemp_pos (u : UnitSystem) (r : Rescale) {x y : M} (h : y < x) :
    0 < physTemp u r x y :=
  div_pos (temp_pos r h) u.kB_pos

/-- **零物理温度 ⟺ 零离散温度（W1）**：k_B 非零保证零温判据
    在物理读数上原样继承——零物理温度 ⟺ 能量平台。 -/
theorem physTemp_zero_iff (u : UnitSystem) (r : Rescale) (x y : M) :
    physTemp u r x y = 0 ↔ temp r x y = 0 := by
  constructor
  · intro h
    have hbridge := physTemp_mul_kB u r x y
    rw [h, zero_mul] at hbridge
    exact hbridge.symm
  · intro h
    have hbridge := physTemp_mul_kB u r x y
    rw [h] at hbridge
    rcases mul_eq_zero.mp hbridge with h1 | h2
    · exact h1
    · exact absurd h2 u.kB_ne

end CSQIT.Dimensions
