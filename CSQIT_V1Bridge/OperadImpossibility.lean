/-
================================================================================
CSQIT_V1Bridge — 有序 operad 的不可嵌入性与自生成满射的 Cantor 否定（G22–G23）
模块: CSQIT_V1Bridge.OperadImpossibility
版本: v0.1.0（2026-11-07）
================================================================================

承接 `BOUNDARIES.md` §14（G19）与 §12.7（「方向信息不可由 compose 导出」）。
上一轮把「非交换方向」判为与 v23 冲突（D），但那只针对**二元**复合的
交换性。V1 A1 的 operad 本体还有一层更强的有序结构：
操作有**有序的多个输入**，并允许不同的括号化（树形 assembly）。

本模块把这两件事机器检查：

  §1 G22：对一棵有序二叉树，任何保持 `node ↦ compose` 的求值，
      只要 `compose` 结合，其值只依赖**叶子数**，不依赖树形。
      因此不存在从有序二叉树到任何结合载体的**单射**装配：
      `¬ ∃ F, (∀ l r, F (node l r) = compose (F l) (F r)) ∧ Injective F`。
      结论（A 档，否定）：v23 的 `AxiomA.compose_assoc` 使有序 operad
      的括号结构自动塌缩；A1 的有序多输入不能经 compose 忠实表示。
      这比 G14 更硬：G14 只说明二元复合交换；这里即使不交换，
      结合律本身已足以消灭树形信息。

  §2 G23：任意非平凡载体上不存在满射 `Φ : α → (α → α)`（Cantor/Lawvere）。
      这把 G3 从「Bool 有限反例」推广到**一般类型**，从而关闭 22 号
      §5.3 / G3 中未机检的「无限载体」情形。
      边界：这只针对 A2 的**一元翻译**（O 的自生成满射到 O→O）；
      V1 A2 的原生 operad 语义（`Φ : O → End(O)` 满于 End(O)）仍为 C。

纪律：零新增 axiom、零 sorry；只 import 既有模块；
      不修改 CSQIT_W1 / CSQIT_Enhanced / 既有 V1Bridge 文件。
================================================================================ -/

import CSQIT_V1Bridge.PowerStructure
import Mathlib.Logic.Nontrivial.Defs

namespace CSQIT_V1Bridge

open CSQIT_W1.CompilerAxioms
open CSQIT_W1.Foundation

/-! ============================================================================
    §1. G22：有序二叉树的结合塌缩
   ============================================================================ -/

/-- 有序二叉树（只有形状与左右顺序，无标签）：
    `leaf` 是占位叶子，`node l r` 按左右顺序组合。 -/
inductive OrderedTree where
  /-- 叶子 -/
  | leaf : OrderedTree
  /-- 有序二叉节点：左、右 -/
  | node : OrderedTree → OrderedTree → OrderedTree
deriving DecidableEq

namespace OrderedTree

/-- 叶子数。 -/
def leafCount : OrderedTree → ℕ
  | leaf => 1
  | node l r => leafCount l + leafCount r

/-- 叶子数恒为正。 -/
theorem leafCount_pos : ∀ t : OrderedTree, 0 < t.leafCount
  | leaf => by simp [leafCount]
  | node l r => by
    have hl : 0 < l.leafCount := leafCount_pos l
    have hr : 0 < r.leafCount := leafCount_pos r
    simp [leafCount]
    omega

end OrderedTree

/-- 把有序二叉树按左右顺序求值到半群：`leaf ↦ g`，`node l r ↦ g(l) ∘ g(r)`。 -/
def treeEval {C : Type*} (compose : C → C → C) (g : C) : OrderedTree → C
  | .leaf => g
  | .node l r => compose (treeEval compose g l) (treeEval compose g r)

/-- **G22a（W1，A 档，核心引理）**：只要 `compose` 结合，任意有序二叉树的值
    只依赖叶子数：`eval t = power g (leafCount t - 1)`。

    因此括号化（树形）信息在结合律下完全丢失。证明只用结合律与原来的
    `power_add`（`PowerStructure` §2），不需要交换律。 -/
theorem treeEval_eq_power_leafCount {C : Type*} (compose : C → C → C)
    (assoc : ∀ x y z : C, compose (compose x y) z = compose x (compose y z))
    (g : C) : ∀ t : OrderedTree,
      treeEval compose g t = power compose g (t.leafCount - 1) := by
  intro t
  induction t with
  | leaf => simp [treeEval, OrderedTree.leafCount, power]
  | node l r ihl ihr =>
    have hl : 0 < l.leafCount := OrderedTree.leafCount_pos l
    have hr : 0 < r.leafCount := OrderedTree.leafCount_pos r
    simp only [treeEval, OrderedTree.leafCount]
    rw [ihl, ihr]
    rw [power_add assoc g (l.leafCount - 1) (r.leafCount - 1)]
    congr 1
    omega

/-- 两个叶子数相同、形状不同的具体树。 -/
def treeLeftNested : OrderedTree :=
  .node (.node .leaf .leaf) .leaf

/-- 另一棵同叶子数（3）但形状不同的树。 -/
def treeRightNested : OrderedTree :=
  .node .leaf (.node .leaf .leaf)

/-- 二者是不同的有序树。 -/
theorem treeLeftNested_ne_treeRightNested : treeLeftNested ≠ treeRightNested := by
  decide

/-- **G22b（W1，A 档，否定）**：任何有序二叉树求值都不是单射。

    取同叶子数的两棵树：值相同（G22a），树不同（`decide`）。
    因此有序括号结构不能被任何结合半群忠实承载。 -/
theorem treeEval_not_injective {C : Type*} (compose : C → C → C)
    (assoc : ∀ x y z : C, compose (compose x y) z = compose x (compose y z))
    (g : C) : ¬ Function.Injective (treeEval compose g) := by
  intro hinj
  have h1 : treeEval compose g treeLeftNested = power compose g 2 := by
    rw [treeEval_eq_power_leafCount compose assoc g treeLeftNested]
    norm_num [treeLeftNested, treeRightNested, OrderedTree.leafCount]
  have h2 : treeEval compose g treeRightNested = power compose g 2 := by
    rw [treeEval_eq_power_leafCount compose assoc g treeRightNested]
    norm_num [treeLeftNested, treeRightNested, OrderedTree.leafCount]
  have heq : treeEval compose g treeLeftNested = treeEval compose g treeRightNested := by
    rw [h1, h2]
  exact treeLeftNested_ne_treeRightNested (hinj heq)

/-- **G22c（W1，A 档，否定）**：不存在从有序二叉树到结合载体的**忠实装配**。

    即：任何满足 `F (node l r) = compose (F l) (F r)` 的映射 `F` 必不单射。
    这正是「A1 的有序 operad 不能被 v23 的 compose 忠实表示」的精确否定式；
    它不依赖交换律，只依赖结合律。 -/
theorem no_faithful_ordered_embedding {C : Type*} (compose : C → C → C)
    (assoc : ∀ x y z : C, compose (compose x y) z = compose x (compose y z)) :
    ¬ ∃ F : OrderedTree → C,
      (∀ l r, F (.node l r) = compose (F l) (F r)) ∧ Function.Injective F := by
  rintro ⟨F, hF, hinj⟩
  have hleaf : F = treeEval compose (F .leaf) := by
    funext t
    induction t with
    | leaf => rfl
    | node l r ihl ihr =>
      rw [hF l r, ihl, ihr]
      rfl
  have hte_inj : Function.Injective (treeEval compose (F .leaf)) := by
    rw [← hleaf]
    exact hinj
  exact treeEval_not_injective compose assoc (F .leaf) hte_inj

/-- **G22d（W1，A 档，否定，v23 实例）**：在任意 `AxiomA` 模型上，
    有序二叉树都不能经 `compose` 忠实嵌入。直接实例化 `compose_assoc`。 -/
theorem no_faithful_ordered_embedding_axiomA {M C : Type*} [A : AxiomA M C] :
    ¬ ∃ F : OrderedTree → C,
      (∀ l r, F (.node l r) = A.compose (F l) (F r)) ∧ Function.Injective F :=
  no_faithful_ordered_embedding A.compose A.compose_assoc

/-! ============================================================================
    §2. G23：一般载体的自生成满射不存在（Cantor/Lawvere）
   ============================================================================ -/

/-- **G23（W1，A 档，否定）**：任意非平凡类型 `α` 上，不存在满射
    `Φ : α → (α → α)`。

    对角化构造：给定满射 `Φ`，取一对不同元素 `a ≠ b`，定义
    `g x := if Φ x x = a then b else a`。由满射性 `g = Φ y`，在 `y` 处取值：
    `Φ y y = g y` 与 `g` 的定义直接矛盾。

    这把 G3 的有限反例（`Bool`）推广到所有非平凡载体，关闭 22 号 §5.3
    登记为「未机检」的无限情形。注意：`Unit` 是唯一例外（函数空间单点），
    故 `Nontrivial` 不可去掉。 -/
theorem no_surjective_self_pi {α : Type*} [Nontrivial α] :
    ¬ ∃ Φ : α → (α → α), Function.Surjective Φ := by
  classical
  rintro ⟨Φ, hsurj⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let g : α → α := fun x => if Φ x x = a then b else a
  obtain ⟨y, hy⟩ := hsurj g
  have h1 : Φ y y = g y := congrFun hy y
  by_cases h : Φ y y = a
  · have hgb : g y = b := by simp [g, h]
    exact hab (h.symm.trans (h1.trans hgb))
  · have hga : g y = a := by simp [g, h]
    exact h (h1.trans hga)

/-- **G23′（W1，A 档）**：任意非平凡 `AxiomA` 模型的规则载体上，
    不存在「自生成满射」`Φ : C → (C → C)`。

    这是 V7 A2 的**一元翻译**的直接否定：A2 要求 `Φ : O → End(O)`
    忠实且满；若把 `End(O)` 按一元读法取为 `O → O` 全体，则满射不可能。
    边界：V1 A2 的原生 operad 语义（`End` 仅指 operad 自同态）
    不等同于全体函数空间，故该原主张仍为 C 档，不能写成「A2 已证否」。 -/
theorem no_surjective_self_map_of_axiomA {M C : Type*} [A : AxiomA M C]
    [Nontrivial C] :
    ¬ ∃ Φ : C → (C → C), Function.Surjective Φ :=
  no_surjective_self_pi

/-! ============================================================================
    汇总：G22–G23 四档

  新增结论（全部 A 档、零新增公设、零 sorry）：

    G22a  结合律 ⇒ 有序树值只依赖叶子数（treeEval_eq_power_leafCount）
    G22b  任何 order-preserving tree eval 都不是单射（treeEval_not_injective）
    G22c  不存在忠实（单射）的有序 operad 装配（no_faithful_ordered_embedding）
    G22d  v23 的 AxiomA 上版本（no_faithful_ordered_embedding_axiomA）
    G23   任意非平凡 α 上无满射 α → (α→α)（no_surjective_self_pi）
    G23′  AxiomA 载体上的同类否定（no_surjective_self_map_of_axiomA）

  信息增益：
    1. 把「operad 的有序多输入不能架在 v23 上」从口头判定升为机检否定：
       不仅是 G14 的「二元交换」，而是结合律本身就消灭括号结构。
       即使未来放弃交换律，A1 的有序 operad 仍无法忠实嵌入 AxiomA。
    2. 把 G3 的有限反例推广到一般载体，关闭「无限载体未机检」的缺口；
       同时明确保留边界：A2 的 operad 原生语义仍为 C。
================================================================================ -/

end CSQIT_V1Bridge
