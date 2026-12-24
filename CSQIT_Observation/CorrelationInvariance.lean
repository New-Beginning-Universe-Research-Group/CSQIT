/- ================================================================================
CSQIT — 观测与因果接口（二）：关联不变性——信使必然变形，因果关联才是不变量
文件: CSQIT_Observation/CorrelationInvariance.lean
日期: 2026-12-24

================================================================================
定位与动机
================================================================================

用户判读（2026-12-24 晚，预言账本 P-09 候选备注）：
  · 「信使必然变形，因果关联才是不变量」——光从发射到抵达，频率、相位、
    方向、偏振全是振幅侧的量，一路上全被改写；唯一不变的是因果结构
    那一侧——「那次发射与这次接收因果相连」这个事实。
  · 框架对照：`flowAmplitude_not_layerInvariant`（LayerCuts，A 档）——
    振幅沿流跑动、不层不变；固定的是因果结构那一侧。

本文件把「结构侧固定、振幅侧流动」从哲学判读落成 W1 定理
（纯序结构 + Mathlib，零物理假设）：

  1. `CorrEmbedding`：序嵌入——保序且反映 ≤ 的自映射。
  2. `correlation_invariant`（定理 A1）：序嵌入下因果关联（≤）逐点不变。
  3. `lt_correlation_invariant`：严格关联（<）也不变。
  4. `causalPastSet_preimage` / `causalPastSet_image`：因果过去在序嵌入下
     协变——关联网整体平移、逐点对应，「关联不变」的集合版。
  5. 两点离散模型上的变形实在性：`swapTwo` 是序自同构（关联全保），
     而信使标记 `ampTwo` 在其作用下改变——「变形」与「关联」是两个
     独立的结构层，可以独立变化。

与 P-09 两道关口的关系：不架桥，但把第一道关口（温度 ↔ 因果熵）的
「两侧」第一次给出形式化名字：温度若对应因果熵，则它属于不变侧
（结构侧）；频率属于变形侧（振幅侧）。E = hν 桥接的两侧分属两层。

诚实边界：本文件证明的是序结构的数学性质；物理对应仍是 W2/W3。
与 EnergyFrequency 的 PhaseRotation 的对应：相位旋转正是振幅侧变形
的物理实例（保模长、改相位），本文件的序嵌入是结构侧不变的数学骨架。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy

namespace CSQIT.Observation

open CSQIT.ScaleEntropy

variable {M : Type*} [Preorder M]

/-! ## 1. 序嵌入 -/

/-- **序嵌入**：保序、反映 ≤ 且单射的自映射。

    `mono`：关联正向保持；`reflect`：关联反向保持；`inj`：点不合并。
    合起来：`x ≤ y ↔ e x ≤ e y`——因果关联的双向不变量。 -/
structure CorrEmbedding (M : Type*) [Preorder M] where
  toFun : M → M
  mono : ∀ {x y : M}, x ≤ y → toFun x ≤ toFun y
  reflect : ∀ {x y : M}, toFun x ≤ toFun y → x ≤ y
  inj : Function.Injective toFun

namespace CorrEmbedding

/-- 序嵌入是单射（W1）：结构公理直接给出。 -/
theorem injective (e : CorrEmbedding M) : Function.Injective e.toFun := e.inj

/-- **定理 A1（W1）**：序嵌入下因果关联逐点不变：
    `x ≤ y ↔ e x ≤ e y`。 -/
theorem correlation_invariant (e : CorrEmbedding M) {x y : M} :
    x ≤ y ↔ e.toFun x ≤ e.toFun y :=
  ⟨e.mono, e.reflect⟩

/-- **严格关联不变（W1）**：`x < y ↔ e x < e y`。 -/
theorem lt_correlation_invariant (e : CorrEmbedding M) {x y : M} :
    x < y ↔ e.toFun x < e.toFun y := by
  have key : ∀ {a b : M}, a < b → e.toFun a < e.toFun b := by
    intro a b h
    obtain ⟨hle, hnge⟩ := lt_iff_le_not_ge.mp h
    exact lt_of_le_not_ge (e.mono hle) fun hle' => hnge (e.reflect hle')
  constructor
  · exact key
  · intro h
    obtain ⟨hle, hnge⟩ := lt_iff_le_not_ge.mp h
    exact lt_of_le_not_ge (e.reflect hle) fun hle' => hnge (e.mono hle')

end CorrEmbedding

/-! ## 2. 因果过去的协变 -/

/-- 因果过去的集合版（与 ScaleEntropy 的 Finset 版同义）。 -/
def causalPastSet (x : M) : Set M := {y | y < x}

/-- **因果过去的协变（W1）**：序嵌入下，像的因果过去的原像 = 因果过去。
    关联网整体平移、逐点对应——「关联不变」的集合版。 -/
theorem causalPastSet_preimage (e : CorrEmbedding M) (x : M) :
    e.toFun ⁻¹' causalPastSet (e.toFun x) = causalPastSet x := by
  ext y
  simp only [Set.mem_preimage, causalPastSet, Set.mem_setOf_eq,
    ← e.lt_correlation_invariant]

/-- **因果过去的像（W1，满情形）**：满序嵌入下，因果过去的像 =
    像的因果过去——关联网在像侧完整重现。 -/
theorem causalPastSet_image (e : CorrEmbedding M)
    (hsurj : Function.Surjective e.toFun) (x : M) :
    e.toFun '' causalPastSet x = causalPastSet (e.toFun x) := by
  ext z
  simp only [Set.mem_image, causalPastSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact e.lt_correlation_invariant.mp hy
  · intro hz
    obtain ⟨w, rfl⟩ := hsurj z
    exact ⟨w, e.lt_correlation_invariant.mpr hz, rfl⟩

/-! ## 3. 变形的实在性：两点离散模型 -/

section TwoPointModel

/-- 两点离散模型：`a` 与 `b` 互不可比（只有自反关联）。 -/
inductive Two where
  | a | b

instance twoPreorder : Preorder Two where
  le x y := x = y
  le_refl _ := rfl
  le_trans := fun x y z h1 h2 => Eq.trans h1 h2

/-- 对换映射：交换两点。 -/
def swapTwo : Two → Two
  | Two.a => Two.b
  | Two.b => Two.a

theorem swapTwo_mono {x y : Two} (h : x ≤ y) : swapTwo x ≤ swapTwo y := by
  have h' : x = y := h
  show swapTwo x = swapTwo y
  rw [h']

theorem swapTwo_reflect {x y : Two} (h : swapTwo x ≤ swapTwo y) : x ≤ y := by
  have h' : swapTwo x = swapTwo y := h
  cases x <;> cases y <;> simp [swapTwo] at h' ⊢

theorem swapTwo_surj : Function.Surjective swapTwo := by
  intro y
  cases y with
  | a => exact ⟨Two.b, rfl⟩
  | b => exact ⟨Two.a, rfl⟩

theorem swapTwo_inj : Function.Injective swapTwo := by
  intro x y hEq
  cases x <;> cases y <;> simp [swapTwo] at hEq ⊢

/-- 两点模型上的序自同构：对换是关联不变量。 -/
def swapTwoAuto : CorrEmbedding Two where
  toFun := swapTwo
  mono := swapTwo_mono
  reflect := swapTwo_reflect
  inj := swapTwo_inj

/-- 信使标记：一个任意的振幅侧取值。 -/
def ampTwo : Two → ℕ
  | Two.a => 0
  | Two.b => 1

/-- **变形实在性（W1）**：存在序自同构与信使标记，使关联网逐点不变
    而信使值改变：`ampTwo (swapTwo a) ≠ ampTwo a`。

    **「变形」与「关联」是两个独立的结构层，可以独立变化**——
    这正是 LayerTower「塔不能分层公理」约束下允许的自由度：
    每层不同的只能是组合规则，公理层（序结构）永远是一套。 -/
theorem messenger_deforms :
    ampTwo (swapTwo Two.a) ≠ ampTwo Two.a := by
  simp [ampTwo, swapTwo]

/-- 对合性：信使值在对换轨道上循环，而关联两次对换后回到自身——
    振幅侧流动、结构侧恒定。 -/
theorem swapTwo_involutive (x : Two) : swapTwo (swapTwo x) = x := by
  cases x <;> simp [swapTwo]

end TwoPointModel

end CSQIT.Observation
