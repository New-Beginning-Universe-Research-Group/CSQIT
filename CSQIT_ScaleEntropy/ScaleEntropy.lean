/-
CSQIT — 尺度—因果熵桥：约束机制随尺度分层的形式化
文件: CSQIT_ScaleEntropy/ScaleEntropy.lean
日期: 2026-12-23

================================================================================
定位与动机
================================================================================
用户直觉（2026-12-23）：物理宇宙的基本规则对量子、原子、分子约束明确且强力
（逐事件动力学定律），再往上约束的机制就开始不一样（统计、选择、普适类）。

仓库既有基础：
  · 第六轮「宇宙层级性」命题（BOUNDARIES §7，IndependenceCheck.lean）：
    层级组成性（上层量 = 下层量的函数）与层级分离（基本公理不直接决定
    全集层值，即「集合层的规律是另一层的规律」）已证；
    「影响度量随层级递减」未定量定义——本文件补其因果熵侧的形式骨架。
  · DerivedLaws/ZerothLaw.lean（未编译，W2 条件性）：温度 = 因果熵。
  · P-09（预言账本候选）：绝对零度不可达 ⟺ 因果序无首元。

本文件建立三座小桥（全部 W1，纯序结构 + Mathlib，零物理假设）：
  桥 1（严格增长）：沿因果序，因果熵严格递增——「越往上，因果熵越大」。
  桥 2（绝对零度定位）：因果熵为零 ⟺ 极小元；分级结构中绝对零度只能
        出现在基底层——P-09 与尺度层级的接点。
  桥 3（ℕ 型模型中熵 = 层级）：在 DETERMINACY 假设 7「物理宇宙 ≃ ℕ 型
        层级分解结构」的最小实现（Fin (N+1) 与自然序、层级 = 恒等）中，
        因果熵恰好等于层级指标——「约束机制随尺度分层」在该模型中
        成为「熵随层级线性增长」。

物理诠释（W3，不构成定理）：微观事件因果熵低，约束以逐事件定律出现；
宏观事件因果熵巨大，约束以统计结构出现——「约束机制随尺度分层」
是因果熵随尺度增长的另一名字（账本 P-09 候选备注，2026-12-23）。

纪律：零新增 axiom、零 sorry；不改动任何既有文件；独立目录。
================================================================================
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic

open scoped Classical

namespace CSQIT.ScaleEntropy

/-! ## 因果熵（自含最小定义，与 ZerothLaw.lean 同构） -/

variable {M : Type*} [Preorder M] [Fintype M]

/-- 因果过去：因果先于 `x` 的事件全体。 -/
noncomputable def causalPast (x : M) : Finset M :=
  Finset.univ.filter (· < x)

/-- 因果熵：因果过去的事件数（ZerothLaw.lean 同构定义，此处自含）。 -/
noncomputable def causalEntropy (x : M) : ℕ :=
  (causalPast x).card

theorem mem_causalPast_iff {x y : M} : y ∈ causalPast x ↔ y < x := by
  simp [causalPast]

/-! ## 桥 1：熵沿因果序严格增长 -/

/-- 因果过去沿序单调：`y < x` 则 `y` 的因果过去含于 `x` 的因果过去。 -/
theorem causalPast_subset_of_lt {x y : M} (h : y < x) : causalPast y ⊆ causalPast x :=
  fun _ hz => mem_causalPast_iff.mpr (lt_trans (mem_causalPast_iff.mp hz) h)

/-- **桥 1（W1）**：沿因果序，因果熵严格递增。

    y < x  ⇒  causalEntropy y < causalEntropy x

物理诠释（W3）：层级越高的事件因果过去越大——「越往上，约束越不逐事件、
越统计」的形式骨架。 -/
theorem causalEntropy_strictMono {x y : M} (h : y < x) :
    causalEntropy y < causalEntropy x := by
  have h1 : causalPast y ⊆ causalPast x := causalPast_subset_of_lt h
  have h2 : y ∈ causalPast x := mem_causalPast_iff.mpr h
  have h3 : y ∉ causalPast y := by simp [causalPast]
  have h4 : insert y (causalPast y) ⊆ causalPast x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact h2
    · exact h1 hz'
  have h5 : (insert y (causalPast y)).card ≤ (causalPast x).card := Finset.card_le_card h4
  rw [Finset.card_insert_of_notMem h3] at h5
  show (causalPast y).card < (causalPast x).card
  omega

/-! ## 桥 2：绝对零度的尺度定位 -/

/-- **桥 2a（W1）**：因果熵为零 ⟺ 极小元（因果过去为空）。

P-09 的结构判据：绝对零度 = 因果熵为零 = 因果过去为空 = 因果序最小元。 -/
theorem causalEntropy_zero_iff_minimal {x : M} :
    causalEntropy x = 0 ↔ ∀ y : M, ¬ (y < x) := by
  simp [causalEntropy, causalPast, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- 分级（尺度结构）：层映射 + 沿序单调 + 过去分层稠密。

物理诠释（W3）：`layer` = 尺度层级；`dense` 说「上层的每个事件，
其因果过去触及下面每一层」——层级塔的因果版本。 -/
structure Grading (M : Type*) [Preorder M] where
  layer : M → ℕ
  mono : ∀ {x y : M}, y < x → layer y ≤ layer x
  dense : ∀ (x : M) (m : ℕ), m < layer x → ∃ y : M, y < x ∧ layer y = m

/-- **桥 2b（W1）**：分级结构中，层级 ≤ 因果熵。

证明：过去中每一层各取一个见证，不同层的见证不同，
故因果过去至少含 `layer x` 个元素。 -/
theorem layer_le_causalEntropy (g : Grading M) (x : M) :
    g.layer x ≤ causalEntropy x := by
  classical
  choose f hf using g.dense x
  set s := Finset.range (g.layer x) with hs
  have hinj : Function.Injective (fun m : {m // m ∈ s} =>
      f m.1 (Finset.mem_range.mp m.property)) := by
    intro a b hab
    have h1 := hf a.1 (Finset.mem_range.mp a.property)
    have h2 := hf b.1 (Finset.mem_range.mp b.property)
    have h3 : g.layer (f a.1 (Finset.mem_range.mp a.property)) =
        g.layer (f b.1 (Finset.mem_range.mp b.property)) := congrArg g.layer hab
    rw [h1.2, h2.2] at h3
    exact Subtype.ext h3
  have hsub : (s.attach.image fun m : {m // m ∈ s} =>
      f m.1 (Finset.mem_range.mp m.property)) ⊆ causalPast x := by
    intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    exact mem_causalPast_iff.mpr (hf m.1 (Finset.mem_range.mp m.property)).1
  have hcard : (s.attach.image (fun m : {m // m ∈ s} =>
      f m.1 (Finset.mem_range.mp m.property))).card ≤ (causalPast x).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hs, Finset.card_range] at hcard
  show g.layer x ≤ (causalPast x).card
  exact hcard

/-- **桥 2c（W1）**：分级结构中，绝对零度（因果熵为零）只能出现在基底层。

P-09 接口（W3）：若物理上确立「绝对零度不可达」，则在任何分级结构中
不存在「熵为零却不在基底层」的事件——绝对零度被尺度结构定位在基底层；
若基底层本身无首元，则绝对零度处处不可达（P-09 的两道关口之一）。 -/
theorem absolute_zero_only_at_base (g : Grading M) {x : M}
    (h0 : causalEntropy x = 0) : g.layer x = 0 :=
  Nat.le_zero.mp ((layer_le_causalEntropy g x).trans_eq h0)

/-- **约束分层二分（W1）**：分级结构中每个事件，要么在基底层
（熵可为零，逐事件约束域），要么因果熵 ≥ 1（统计约束域：
其状态必然依赖因果过去）。 -/
theorem layer_zero_or_entropy_pos (g : Grading M) (x : M) :
    g.layer x = 0 ∨ 1 ≤ causalEntropy x := by
  rcases Nat.eq_zero_or_pos (g.layer x) with h | h
  · exact Or.inl h
  · refine Or.inr (Nat.pos_of_ne_zero fun h0 => ?_)
    exact absurd (absolute_zero_only_at_base g h0) (by omega)

/-! ## 桥 3：ℕ 型层级模型中熵 = 层级 -/

section NatModel

variable (N : ℕ)

/-- ℕ 型层级模型：载体 `Fin (N+1)`，因果序为自然序，层级为恒等。

即 DETERMINACY 假设 7「物理宇宙 ≃ ℕ 型层级分解结构」的最小实现。 -/
def natGrading : Grading (Fin (N+1)) where
  layer x := x.val
  mono := fun h => Nat.le_of_lt (Fin.lt_def.mp h)
  dense := by
    rintro x m hm
    exact ⟨⟨m, lt_trans hm (Fin.is_lt x)⟩, Fin.lt_def.mpr hm, rfl⟩

/-- **桥 3（W1）**：ℕ 型层级模型中，因果熵恰好等于层级指标。

「约束机制随尺度分层」在该模型中成为：熵 = 层级，随尺度线性增长——
第六轮已证的层级累积（8 < 64 < 420 < 840）在熵语言下即
熵的严格递增序列。 -/
theorem causalEntropy_eq_layer (x : Fin (N+1)) :
    causalEntropy x = x.val := by
  classical
  have hval : (causalPast x).image Fin.val = Finset.range x.val := by
    apply Finset.ext
    intro k
    constructor
    · intro hmem
      obtain ⟨y, hy_mem, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_range.mpr (Fin.lt_def.mp (mem_causalPast_iff.mp hy_mem))
    · intro hk
      have hk' : k < x.val := Finset.mem_range.mp hk
      exact Finset.mem_image.mpr ⟨⟨k, lt_trans hk' (Fin.is_lt x)⟩,
        mem_causalPast_iff.mpr (Fin.lt_def.mpr hk'), rfl⟩
  have hinj : ((causalPast x).image Fin.val).card = (causalPast x).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  rw [causalEntropy, ← hinj, hval, Finset.card_range]

end NatModel

end CSQIT.ScaleEntropy
