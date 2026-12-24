/- ================================================================================
CSQIT — 观测与因果接口（三）：观测通道——看见就是吃掉信使
文件: CSQIT_Observation/ObservationChannel.lean
日期: 2026-12-24

================================================================================
定位与动机
================================================================================

用户判读（2026-12-24 晚，预言账本 P-09 候选备注）：
  · 「看见就是吃掉信使」——检测一个光子的唯一方式就是吸收它；观测
    作为两个因果网之间的通道，必然对信使做手脚。
  · 「两个因果网拓扑不同但都真实、接口相通」——接口需要的是允许
    有损的对应，不是同构。

仓库既有基础（LayerCuts，A 档）：
  · `no_amplitude_factorization_of_not_injective`：非单射 π（真粗粒化）
    不可能守恒振幅——「降维必然改变振幅标签」。
  · `compressionRatio_add_nullity`：压缩比 + 相对零度 = 1（信息损失的
    精确记账）。

本文件把「观测通道」落成第一个可机检的定义（纯序结构 + Mathlib，
零物理假设）：

  1. `ObsChannel`：观测通道 = 两个因果格之间的保序映射——
     「两个因果网接口」的第一个形式化对象。
  2. `FactorsThrough` + `factors_iff_fiberConst`（定理 B1）：振幅标记
     能经通道因子化 ⟺ 纤维上恒定——有损通道只能传递纤维上恒定的
     振幅标记（LayerCuts 记账定理的通道版）。
  3. `exists_merged_pair`（定理 B2）：有限载体上非单射通道必合并
     不同点对（鸽笼）。
  4. `merged_pair_loses_amplitude`（定理 B3）：合并即丢失——被合并的
     点上取不同值的振幅标记不能通过。
  5. `merged_indistinguishable`：被合并的点经通道不可分辨。
  6. `channel_creates_correlation`（定理 B4）：通道可制造源中不存在的
     关联——观测不是被动转录。
  7. `card_image_add_lost`：信息记账恒等式——像的大小 + 丢失数 =
     载体大小（`compressionRatio_add_nullity` 的通道版）。

诚实边界：本文件证明的是序结构与计数的数学性质；「测量 = 粗粒化」
的物理对应仍是 W2/W3。与 LayerCuts 的关系：B1/B3 是
`no_amplitude_factorization_of_not_injective` 的自含版本（不依赖
AxiomA/AxiomC 签名，适用于任意振幅标记）；LayerCuts 版在框架
公理体系内，本文件版在任意序结构上——两者互为对照。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic
import CSQIT_Observation.CorrelationInvariance

namespace CSQIT.Observation

/-! ## 1. 观测通道的定义 -/

/-- **观测通道**：两个因果格之间的保序映射——「两个因果网接口」的
    第一个形式化对象。物理判读（W3）：观测者的记录行为 = 从被观测网
    到记录网的通道；通道保序（真实关联不被颠倒），但不必单射
    （有损是常态）。 -/
structure ObsChannel (M M' : Type*) [Preorder M] [Preorder M'] where
  toFun : M → M'
  mono : ∀ {x y : M}, x ≤ y → toFun x ≤ toFun y

/-- **保真方向（W1）**：通道保持真实关联——源中的因果关联经通道
    仍为关联。观测可以失真，但不颠倒因果。 -/
theorem channel_preserves_correlation {M M' : Type*} [Preorder M] [Preorder M']
    (π : ObsChannel M M') {x y : M} (h : x ≤ y) :
    π.toFun x ≤ π.toFun y :=
  π.mono h

/-! ## 2. 振幅标记的因子化 -/

/-- **因子化**：振幅标记 `a` 经通道 `π` 因子化——存在像侧标记 `a'`
    使 `a = a' ∘ π`。即：信使的全部取值信息都能从通道输出恢复。 -/
def FactorsThrough {M M' V : Type*} (a : M → V) (π : M → M') : Prop :=
  ∃ a' : M' → V, ∀ x, a x = a' (π x)

/-- **定理 B1（W1）**：因子化 ⟺ 纤维上恒定。

    观测通道能传递的振幅标记，恰是那些在被合并的点上取相同值的
    标记——「有损观测必然丢失振幅信息」的精确形式
    （LayerCuts `no_amplitude_factorization_of_not_injective` 的
    自含通道版）。 -/
theorem factors_iff_fiberConst {M M' V : Type*} [Nonempty V]
    (a : M → V) (π : M → M') :
    FactorsThrough a π ↔ ∀ x y, π x = π y → a x = a y := by
  constructor
  · rintro ⟨a', ha⟩ x y hEq
    rw [ha x, ha y, hEq]
  · intro h
    classical
    refine ⟨fun y' => if hmem : y' ∈ Set.range π then
      a (Classical.choose (Set.mem_range.mp hmem)) else Classical.arbitrary V,
      fun x => ?_⟩
    have hmem : π x ∈ Set.range π := Set.mem_range.mpr ⟨x, rfl⟩
    show a x = if hmem : π x ∈ Set.range π then
      a (Classical.choose (Set.mem_range.mp hmem)) else Classical.arbitrary V
    rw [dif_pos hmem]
    exact h x _ (Classical.choose_spec (Set.mem_range.mp hmem)).symm

/-! ## 3. 有损通道的代价 -/

/-- **定理 B2（W1）**：有限载体上非单射通道必合并不同点对（鸽笼）。 -/
theorem exists_merged_pair {M M' : Type*} [Fintype M] {π : M → M'}
    (hπ : ¬ Function.Injective π) :
    ∃ x y : M, x ≠ y ∧ π x = π y := by
  by_contra hContra
  refine hπ fun x y hEq => ?_
  by_cases hxy : x = y
  · exact hxy
  · exact absurd ⟨x, y, hxy, hEq⟩ hContra

/-- **定理 B3（W1）**：合并即丢失：若通道合并 `x ≠ y`，则任何在
    `x`、`y` 上取不同值的振幅标记都不能经通道因子化——
    「看见就是吃掉信使」的代数形式。 -/
theorem merged_pair_loses_amplitude {M M' V : Type*} {π : M → M'} {x y : M}
    (hMerge : π x = π y) {a : M → V} (hne : a x ≠ a y) :
    ¬ FactorsThrough a π := by
  rintro ⟨a', ha⟩
  exact hne (by rw [ha x, ha y, hMerge])

/-- **不可分辨（W1）**：被合并的点经通道不可分辨——像侧对
    纤维内部的区分完全失明。 -/
theorem merged_indistinguishable {M M' : Type*} [Preorder M'] {π : M → M'}
    {x y : M} (h : π x = π y) (z : M) :
    (π x ≤ π z ↔ π y ≤ π z) ∧ (π z ≤ π x ↔ π z ≤ π y) := by
  constructor
  · constructor
    · intro h'; rw [← h]; exact h'
    · intro h'; rw [h]; exact h'
  · constructor
    · intro h'; rw [← h]; exact h'
    · intro h'; rw [h]; exact h'

/-! ## 4. 通道可以制造源中不存在的关联 -/

/-- **定理 B4（W1）**：通道可制造源中不存在的关联：存在通道与点对
    `a ≰ b` 而 `π a ≤ π b`——观测不是被动转录，粗粒化会凭空造出
    源里没有的「相邻性」。 -/
theorem channel_creates_correlation :
    ∃ π : Two → Fin 1,
      (∀ {x y : Two}, x ≤ y → π x ≤ π y) ∧
      ¬ (Two.a ≤ Two.b) ∧ π Two.a ≤ π Two.b := by
  refine ⟨fun _ => 0, fun _ => le_refl _, ?_, le_refl _⟩
  intro h
  have h' : Two.a = Two.b := h
  exact Two.a.noConfusion h'

/-! ## 5. 信息记账 -/

/-- **信息记账（W1）**：像的大小 + 丢失数 = 载体大小——
    `compressionRatio_add_nullity`（压缩比 + 相对零度 = 1）的
    观测通道版。 -/
theorem card_image_add_lost {M M' : Type*} [Fintype M] [DecidableEq M']
    (π : M → M') :
    (Finset.univ.image π).card + (Fintype.card M - (Finset.univ.image π).card)
      = Fintype.card M := by
  have h : (Finset.univ.image π).card ≤ Fintype.card M := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := π)
  omega

end CSQIT.Observation
