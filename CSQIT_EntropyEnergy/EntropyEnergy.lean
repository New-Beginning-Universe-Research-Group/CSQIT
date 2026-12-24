/- ================================================================================
CSQIT — 熵-能量对应（第二阶段）：温度与能量两只手握上
文件: CSQIT_EntropyEnergy/EntropyEnergy.lean
日期: 2026-12-25

================================================================================
定位与动机
================================================================================

P-09 账本备注（2026-12-23）指出两只手尚未握上：
  · 手一（温度侧）：温度 = 因果熵（ZerothLaw.lean 骨架，W2 条件性）；
    ScaleEntropy.lean 已证因果熵沿因果序严格递增、熵零 ⟺ 极小元（W1）。
  · 手二（能量侧）：能量 = 频率（E = hν），EnergyFrequency.lean 已证
    涌现频率 = 因果熵（W1 定义性构造）。

本文件补上握手的一块（全部 W1，纯序结构 + ℕ，零物理假设）：

  1. `EnergyScale`：能量标尺——沿因果序严格递增、零点恰在极小元的
     ℕ 值函数。因果熵本身就是能量标尺（温度侧自足）。
  2. `Rescale`：离散换算——严格递增且零点固定的 ℕ → ℕ 映射
     （ℏ 的离散骨架：h 0 = 0 即零频零能，严格递增即能量随频率增长）。
  3. `energy`：能量 = 换算 ∘ 涌现频率 = 换算 ∘ 因果熵。
     `energy_eq_freq`：定义性握手——能量这只手通过涌现频率接到因果熵上。
  4. **握手定理** `energy_le_iff_entropy_le` / `energy_lt_iff_entropy_lt`：
     能量序 = 因果熵序——「更热」与「更高能」在结构上是同一句话，
     因果序是两个读数共同的序。
  5. `rescaled_layer_le_energy`：能量地板——分级结构中能量不低于
     换算后的层级：h(layer x) ≤ energy x。
  6. ℕ 型模型：能量 = 换算∘层级；**频率有隙**（相邻级能量差 ≥ 1，
     无零隙攀爬）；零能 ⟺ 基底层；基底层是严格最小能量态；
     任何非基底事件都有严格更冷的因果前驱（降温步）。
  7. P-09 无限侧：因果序无极小元 ⇒ 每个事件因果熵 ≥ 1、能量 ≥ 1
     ——绝对零度（与零能）处处不可达的结构面。

诚实边界：ℏ 只以抽象换算（严格递增、零点固定）进入，物理量纲与单位
未形式化；「温度 = 因果熵」的物理认定仍为 W2/W3 诠释；P-09 两道关口
（温度↔因果熵架桥、有限/无限模型分界）未过，状态维持候选。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy
import CSQIT_EnergyFrequency.EnergyFrequency

namespace CSQIT.EntropyEnergy

open CSQIT.ScaleEntropy CSQIT.EnergyFrequency

variable {M : Type*} [Preorder M] [Fintype M]

/-! ## 1. 能量标尺 -/

/-- **能量标尺**：沿因果序严格递增、且零点恰在极小元的 ℕ 值函数。

物理诠释（W3）：E = hν 的离散骨架——能量随层级增长、基底层能量为零。 -/
structure EnergyScale (M : Type*) [Preorder M] where
  E : M → ℕ
  strict : ∀ {x y : M}, y < x → E y < E x
  zero_iff_minimal : ∀ x : M, E x = 0 ↔ ∀ y : M, ¬ (y < x)

/-- **温度侧自足（W1）**：因果熵本身就是能量标尺——桥 1（严格递增）
    与桥 2a（熵零 ⟺ 极小元）恰好是能量标尺的两条公理。 -/
noncomputable def causalEntropy_energyScale : EnergyScale M :=
  ⟨causalEntropy, fun hxy => causalEntropy_strictMono hxy,
   fun x => causalEntropy_zero_iff_minimal⟩

/-! ## 2. 离散换算（ℏ 的骨架） -/

/-- **离散换算**：严格递增且零点固定的 ℕ → ℕ 映射。

物理诠释（W3）：h 0 = 0 表示零频零能；严格递增表示 h > 0 时能量随
频率增长。物理量纲（ℏ 的单位）未形式化——这里只取序性质。 -/
structure Rescale where
  h : ℕ → ℕ
  strict : StrictMono h
  zero : h 0 = 0

/-- 换算保持序等价（W1）：h a ≤ h b ↔ a ≤ b。 -/
theorem rescale_le_iff (r : Rescale) {a b : ℕ} : r.h a ≤ r.h b ↔ a ≤ b := by
  constructor
  · intro hc
    by_contra hn
    have hlt : b < a := by omega
    have hlt2 := r.strict hlt
    omega
  · intro c
    exact r.strict.monotone c

/-- 换算的零点唯一（W1）：h a = 0 ↔ a = 0。 -/
theorem rescale_zero_iff (r : Rescale) {a : ℕ} : r.h a = 0 ↔ a = 0 := by
  constructor
  · intro h0
    by_contra hn
    have hp : 0 < a := by omega
    have hlt := r.strict hp
    rw [r.zero] at hlt
    omega
  · intro he
    rw [he]
    exact r.zero

/-! ## 3. 能量的定义与握手 -/

/-- **能量（W1）**：能量 = 换算 ∘ 因果熵。

两只手在此握上：温度 = 因果熵（ZerothLaw 骨架），能量 = h·频率
（h 为换算），而涌现频率 = 因果熵（EnergyFrequency.lean 定义）——
三者为同一因果序的三个读数。 -/
noncomputable def energy (r : Rescale) (x : M) : ℕ := r.h (causalEntropy x)

theorem energy_def (r : Rescale) (x : M) : energy r x = r.h (causalEntropy x) := rfl

/-- **定义性握手（W1）**：能量 = 换算 ∘ 涌现频率——能量侧通过
    EnergyFrequency 的涌现频率定义性接到因果熵上。 -/
theorem energy_eq_freq (r : Rescale) (x : M) : energy r x = r.h (emergentFreq x) := rfl

/-- **能量侧自足（W1）**：能量是能量标尺——随层级严格增长、零点在极小元。 -/
theorem energy_zero_iff_minimal (r : Rescale) {x : M} :
    energy r x = 0 ↔ ∀ y : M, ¬ (y < x) := by
  rw [energy_def, rescale_zero_iff, causalEntropy_zero_iff_minimal]

noncomputable def energy_energyScale (r : Rescale) : EnergyScale M :=
  ⟨energy r, fun hxy => r.strict (causalEntropy_strictMono hxy),
   fun x => energy_zero_iff_minimal r⟩

/-! ## 4. 握手定理：能量序 = 因果熵序 -/

/-- **握手定理（W1）**：能量序 = 因果熵序。

「更热」与「更高能」在结构上是同一句话——温度（= 因果熵）与能量
（= 换算∘频率 = 换算∘因果熵）给出同一个序，因果序是两个读数共同的序。 -/
theorem energy_le_iff_entropy_le (r : Rescale) {x y : M} :
    energy r x ≤ energy r y ↔ causalEntropy x ≤ causalEntropy y := by
  constructor
  · intro hc
    by_contra hn
    have hlt : causalEntropy y < causalEntropy x := by omega
    have h2 : energy r y < energy r x := r.strict hlt
    omega
  · intro c
    exact r.strict.monotone c

/-- 握手定理的严格版（W1）：能量序严格比较同样与因果熵序重合。 -/
theorem energy_lt_iff_entropy_lt (r : Rescale) {x y : M} :
    energy r x < energy r y ↔ causalEntropy x < causalEntropy y := by
  constructor
  · intro hc
    by_contra hn
    have hge : causalEntropy y ≤ causalEntropy x := by omega
    have h2 : energy r y ≤ energy r x := rescale_le_iff r |>.mpr hge
    omega
  · intro hc
    exact r.strict hc

/-! ## 5. 能量地板 -/

/-- **能量地板（W1）**：分级结构中，能量不低于换算后的层级：
    h(layer x) ≤ energy x。层级是能量的下界——「每层一台钟」的能量版：
    层级 m 的事件，能量至少 h(m)。 -/
theorem rescaled_layer_le_energy (r : Rescale) (g : Grading M) (x : M) :
    r.h (g.layer x) ≤ energy r x :=
  r.strict.monotone (layer_le_causalEntropy g x)

/-! ## 6. P-09 无限侧：无极小元则零能不可达 -/

/-- **无首元则零度不可达（W1，P-09 无限侧）**：若因果序无极小元，
    则每个事件因果熵 ≥ 1——绝对零度处处不可达。 -/
theorem no_minimal_forces_positive_entropy (x : M)
    (hno : ∀ y : M, ∃ z : M, z < y) : 1 ≤ causalEntropy x := by
  obtain ⟨z, hz⟩ := hno x
  have h0 : causalEntropy x ≠ 0 := by
    intro h0
    exact (causalEntropy_zero_iff_minimal.mp h0 z) hz
  omega

/-- 能量版（W1）：无极小元则每个事件能量 ≥ 1——零能同样处处不可达。 -/
theorem no_minimal_forces_positive_energy (r : Rescale) (x : M)
    (hno : ∀ y : M, ∃ z : M, z < y) : 1 ≤ energy r x := by
  have h1 : 1 ≤ causalEntropy x := no_minimal_forces_positive_entropy x hno
  have h4 : r.h 0 < r.h (causalEntropy x) := r.strict h1
  rw [r.zero] at h4
  exact h4

/-! ## 7. ℕ 型模型：能量 = 换算∘层级，频率有隙 -/

section NatModel

variable (N : ℕ) (r : Rescale)

/-- **能量 = 换算∘层级（W1）**：ℕ 型模型中能量按换算曲线随层级增长。 -/
theorem energy_eq_rescaled_layer (x : Fin (N+1)) :
    energy r x = r.h x.val := by
  rw [energy_def, causalEntropy_eq_layer]

/-- **频率有隙（W1）**：ℕ 型模型中，每个非基底事件都有直接前驱，
    能量差至少为一——「层级稳定 = 频率有隙」的离散形式：
    能量按整级跳变，不存在零隙攀爬。 -/
theorem energy_gap (x : Fin (N+1)) (hx : 0 < x.val) :
    ∃ y : Fin (N+1), y < x ∧ energy r y + 1 ≤ energy r x := by
  obtain ⟨y, hyval⟩ : ∃ y : Fin (N+1), y.val = x.val - 1 :=
    ⟨⟨x.val - 1, by have := x.isLt; omega⟩, rfl⟩
  refine ⟨y, Fin.lt_def.mpr (by rw [hyval]; omega), ?_⟩
  rw [energy_def, causalEntropy_eq_layer, hyval, energy_def, causalEntropy_eq_layer]
  have hlt := r.strict (show x.val - 1 < x.val by omega)
  omega

/-- **零能唯一（W1）**：ℕ 型模型中，能量为零 ⟺ 在基底层。
    绝对零度在能量语言中的定位：唯一、且在最底层。 -/
theorem energy_zero_iff_base (x : Fin (N+1)) :
    energy r x = 0 ↔ x.val = 0 := by
  rw [energy_def, causalEntropy_eq_layer, rescale_zero_iff]

/-- **基底层是严格最小能量态（W1）**：任何非基底事件的能量严格大于
    基底层——「只能逼近、不可低于零」的离散版。 -/
theorem base_strict_min (x : Fin (N+1)) (hx : x.val ≠ 0) :
    energy r (0 : Fin (N+1)) < energy r x := by
  have h0 : energy r (0 : Fin (N+1)) = r.h 0 := by
    rw [energy_def, causalEntropy_eq_layer, Fin.val_zero]
  rw [h0, energy_def, causalEntropy_eq_layer]
  exact r.strict (by have := x.isLt; omega)

/-- **降温步（W1）**：任何非基底事件都存在严格更冷（能量更低）的
    因果前驱——冷却永远有下一步，直到基底层。

P-09 接口（W3）：有限模型有底，逼近有终点；若宇宙因果序无首元
（P-09 第二道关口的无限侧），则每一步降温都有更冷的下一步，永不终止。 -/
theorem cooling_step (x : Fin (N+1)) (hx : 0 < x.val) :
    ∃ y : Fin (N+1), y < x ∧ energy r y < energy r x := by
  obtain ⟨y, hyval⟩ : ∃ y : Fin (N+1), y.val = x.val - 1 :=
    ⟨⟨x.val - 1, by have := x.isLt; omega⟩, rfl⟩
  refine ⟨y, Fin.lt_def.mpr (by rw [hyval]; omega), ?_⟩
  rw [energy_def, causalEntropy_eq_layer, hyval, energy_def, causalEntropy_eq_layer]
  exact r.strict (by omega)

end NatModel

end CSQIT.EntropyEnergy
