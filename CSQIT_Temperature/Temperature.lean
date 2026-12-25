/- ================================================================================
CSQIT — 温度的离散定义：P-09 第一道关口（温度↔因果熵架桥）的形式化面
文件: CSQIT_Temperature/Temperature.lean
日期: 2026-12-25

================================================================================
定位与动机
================================================================================

P-09 第一道关口是「温度 = 因果熵」的架桥。既有资产：
  · ScaleEntropy.lean：因果熵沿因果序严格递增、熵零 ⟺ 极小元（W1）；
  · EntropyEnergy.lean：能量 = 换算∘涌现频率 = 换算∘因果熵，
    能量序 = 因果熵序（握手定理，W1）。

热力学中温度的本义是能量对熵的导数：T = ∂E/∂S。本文件把这个定义
搬到离散因果塔上（全部 W1，纯序结构 + ℕ + ℚ，零物理假设）：

  1. `tempGen`：一般离散温度——两条 ℕ 值读数之差的斜率（ℚ 值）。
  2. `temp`：能量-熵温度——取 E = energy r、S = causalEntropy。
  3. `tempGen_pos` / `temp_pos`：任何因果步的温度严格为正——
     **零温步不存在**（第三定律的结构面：绝对零度不能由任何一步
     因果攀爬达到，降温只能逼近、不能触底）。
  4. `tempGen_zero_iff`：零温 ⟺ 能量平台（能量无增量的段）——
     结合能量标尺公理，平台上没有因果步可走。
  5. `temp_eq_c_of_linear`：线性换算下任何因果步温度恒等于 c——
     **温度是标尺的斜率，不是状态的属性**。
  6. ℕ 型模型：`tempStep` = 换算曲线的差分（离散导数）；
     `temp_eq_tempStep`：相邻层级温度恰为差分；
     `tempStep_const_iff_linear`：**等温 ⟺ 线性标尺**——
     均匀温度场刻画线性能量标尺；
     `tempStep_mono_iff_convex`：**温度梯度 ⟺ 标尺凸性**——
     温度沿塔上行当且仅当换算曲线中点凸。

诚实边界：温度以 ℚ 斜率进入，物理量纲（k_B、单位制）未形式化；
「温度 = 因果熵」的物理认定仍为 W2/W3 诠释；本文件给出的是第一道
关口的形式化面（温度在框架内有良定义、且与因果熵刚性相扣），
关口本身（物理认定）未过，P-09 状态维持候选。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy
import CSQIT_EntropyEnergy.EntropyEnergy

namespace CSQIT.Temperature

open CSQIT.ScaleEntropy CSQIT.EntropyEnergy

variable {M : Type*} [Preorder M] [Fintype M]

/-! ## 辅助引理（ℕ → ℚ 嵌入的序性质） -/

private theorem cast_sub_pos {a b : ℕ} (h : b < a) : 0 < ((a - b : ℕ) : ℚ) :=
  Nat.cast_pos.mpr (by omega)

private theorem cast_sub_ne_zero {a b : ℕ} (h : b < a) : ((a - b : ℕ) : ℚ) ≠ 0 :=
  ne_of_gt (cast_sub_pos h)

private theorem div_eq_zero_of_den (a : ℚ) {b : ℚ} (hb : b ≠ 0) : a / b = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : a = (a / b) * b := by
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]
    rw [h1, h, zero_mul]
  · intro h; rw [h, zero_div]

/-! ## 1. 一般离散温度 -/

/-- **一般离散温度（W1）**：两条 ℕ 值读数之差的斜率（ℚ 值）。

物理诠释（W3）：T = ∂E/∂S 的离散版——温度是能量-熵曲线的斜率。 -/
noncomputable def tempGen (E S : M → ℕ) (x y : M) : ℚ :=
  ((E x - E y : ℕ) : ℚ) / ((S x - S y : ℕ) : ℚ)

/-- **零温 ⟺ 能量平台（W1）**：熵增步上温度为零，当且仅当能量无增量。
    零温的机制被精确定位：能量平台；结合能量标尺公理（严格递增），
    平台上不存在因果步——绝对零度只能出现在「没有下一步」的地方。 -/
theorem tempGen_zero_iff (E S : M → ℕ) {x y : M}
    (hS : S y < S x) (hEle : E y ≤ E x) :
    tempGen E S x y = 0 ↔ E x = E y := by
  have hden : ((S x - S y : ℕ) : ℚ) ≠ 0 := cast_sub_ne_zero (by omega)
  unfold tempGen
  rw [div_eq_zero_of_den _ hden]
  constructor
  · intro h0
    have h1 : (E x - E y : ℕ) = 0 := Nat.cast_eq_zero.mp h0
    omega
  · intro he
    have h1 : (E x - E y : ℕ) = 0 := by omega
    rw [h1, Nat.cast_zero]

/-- **正温定理（W1）**：两条严格递增读数之间，任何因果步的温度严格为正。 -/
theorem tempGen_pos {E S : M → ℕ} (hE : ∀ a b : M, b < a → E b < E a)
    (hS : ∀ a b : M, b < a → S b < S a) {x y : M} (h : y < x) :
    0 < tempGen E S x y := by
  have h1 := hE x y h
  have h2 := hS x y h
  unfold tempGen
  exact div_pos (cast_sub_pos (by omega)) (cast_sub_pos (by omega))

/-! ## 2. 能量-熵温度 -/

/-- **能量-熵温度（W1）**：温度 = 能量差 / 因果熵差。

温度这只手在此定义性接到因果熵上：分母是因果熵的增量——
温度以因果熵为记账单位度量能量。 -/
noncomputable def temp (r : Rescale) (x y : M) : ℚ :=
  tempGen (energy r) causalEntropy x y

/-- **零温步不存在（W1，第三定律的结构面）**：能量标尺公理下，
    任何因果步的温度严格为正——绝对零度（T = 0）不能由任何一步
    因果攀爬达到；降温只能逼近、不能触底。 -/
theorem temp_pos (r : Rescale) {x y : M} (h : y < x) : 0 < temp r x y :=
  tempGen_pos (fun _ _ hxy => r.strict (causalEntropy_strictMono hxy))
    (fun _ _ hxy => causalEntropy_strictMono hxy) h

theorem temp_ne_zero_of_lt (r : Rescale) {x y : M} (h : y < x) : temp r x y ≠ 0 :=
  ne_of_gt (temp_pos r h)

/-- **等温判据（W1）**：换算线性（h n = c·n）时，任何因果步的温度
    恒等于 c——温度是标尺的斜率，不是状态的属性：
    同一把尺子量出的每一步，温度都一样。 -/
theorem temp_eq_c_of_linear (r : Rescale) {c : ℕ} (hc : ∀ n, r.h n = c * n)
    {x y : M} (h : y < x) : temp r x y = c := by
  have hS : causalEntropy y < causalEntropy x := causalEntropy_strictMono h
  unfold temp tempGen
  have hEx : energy r x = c * causalEntropy x := by rw [energy_def, hc]
  have hEy : energy r y = c * causalEntropy y := by rw [energy_def, hc]
  have hle1 : c * causalEntropy y ≤ c * causalEntropy x :=
    Nat.mul_le_mul (le_refl c) hS.le
  have hnat : (energy r x - energy r y : ℕ)
      = c * (causalEntropy x - causalEntropy y) := by
    rw [hEx, hEy, ← Nat.mul_sub]
  have hsub : ((energy r x - energy r y : ℕ) : ℚ)
      = c * ((causalEntropy x - causalEntropy y : ℕ) : ℚ) := by
    rw [hnat, Nat.cast_mul]
  rw [hsub, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ (cast_sub_ne_zero (by omega)),
    mul_one]

/-! ## 3. ℕ 型模型：温度 = 换算曲线的差分 -/

section NatModel

/-- **离散导数（W1）**：层级 n 与 n+1 之间的温度 = 换算曲线的差分
    h(n+1) − h(n)（分母为 1）。 -/
noncomputable def tempStep (r : Rescale) (n : ℕ) : ℚ :=
  ((r.h (n+1) - r.h n : ℕ) : ℚ)

theorem tempStep_pos (r : Rescale) (n : ℕ) : 0 < tempStep r n :=
  cast_sub_pos (by have := r.strict (Nat.lt_succ_self n); omega)

/-- **相邻温度 = 差分（W1）**：ℕ 型模型中，相邻层级间的温度恰为
    换算曲线的差分——温度是能量-熵曲线的局部斜率。 -/
theorem temp_eq_tempStep (r : Rescale) {N : ℕ} {x y : Fin (N+1)}
    (hadj : y.val + 1 = x.val) : temp r x y = tempStep r y.val := by
  unfold temp tempGen tempStep
  rw [energy_def, causalEntropy_eq_layer, energy_def, causalEntropy_eq_layer, ← hadj]
  have h1 : ((y.val + 1 - y.val : ℕ) : ℚ) = 1 := by
    rw [show y.val + 1 - y.val = 1 from by omega, Nat.cast_one]
  rw [h1, div_one]

/-- **等温 ⟺ 线性标尺（W1）**：温度沿塔恒定，当且仅当换算是线性的
    （h n = c·n）。均匀温度场刻画线性能量标尺——反过来说，
    非线性标尺必然给出随位置变化的温度。 -/
theorem tempStep_const_iff_linear (r : Rescale) :
    (∃ c : ℕ, ∀ n, tempStep r n = (c : ℚ)) ↔ (∃ c : ℕ, ∀ n, r.h n = c * n) := by
  constructor
  · rintro ⟨c, hc⟩
    have key : ∀ n, r.h n = c * n := by
      intro n
      induction n with
      | zero => rw [r.zero, Nat.mul_zero]
      | succ n ih =>
        have hge : r.h n ≤ r.h (n+1) := r.strict.monotone (Nat.le_succ n)
        have hdiff : r.h (n+1) - r.h n = c := Nat.cast_injective (hc n)
        have h1 : r.h (n+1) = r.h n + c := by omega
        rw [h1, ih, Nat.mul_add, Nat.mul_one]
    exact ⟨c, key⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n => ?_⟩
    show ((r.h (n+1) - r.h n : ℕ) : ℚ) = (c : ℚ)
    have hnat : (c * (n+1) - c * n : ℕ) = c := by
      rw [← Nat.mul_sub, show (n+1) - n = 1 from by omega, Nat.mul_one]
    rw [hc n, hc (n+1), hnat]

/-- **温度梯度 ⟺ 标尺凸性（W1）**：温度沿塔上行（差分单调），当且仅当
    换算曲线满足中点凸性 h n + h(n+2) ≥ 2·h(n+1)。
    温度梯度是能量标尺凸性的离散读数——「越往上越热」等价于
    换算曲线下凸。 -/
theorem tempStep_mono_iff_convex (r : Rescale) :
    (∀ n, tempStep r n ≤ tempStep r (n+1)) ↔
    (∀ n, r.h n + r.h (n+2) ≥ 2 * r.h (n+1)) := by
  constructor
  · intro h n
    have hge1 : r.h n ≤ r.h (n+1) := r.strict.monotone (Nat.le_succ n)
    have hge2 : r.h (n+1) ≤ r.h (n+2) := r.strict.monotone (by omega)
    have h2 : (r.h (n+1) - r.h n : ℕ) ≤ (r.h (n+2) - r.h (n+1) : ℕ) := by
      have h1 := h n
      unfold tempStep at h1
      have hEq : r.h (n+1+1) = r.h (n+2) := rfl
      rw [hEq] at h1
      exact Nat.cast_le.mp h1
    omega
  · intro h n
    have h2 := h n
    have hge1 : r.h n ≤ r.h (n+1) := r.strict.monotone (Nat.le_succ n)
    have hge2 : r.h (n+1) ≤ r.h (n+2) := r.strict.monotone (by omega)
    show ((r.h (n+1) - r.h n : ℕ) : ℚ) ≤ ((r.h (n+1+1) - r.h (n+1) : ℕ) : ℚ)
    have hEq : r.h (n+1+1) = r.h (n+2) := rfl
    rw [hEq, Nat.cast_le]
    omega

end NatModel

end CSQIT.Temperature
