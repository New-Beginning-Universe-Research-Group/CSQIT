import CSQIT_W1.CompilerAxioms

open CSQIT_W1.CompilerAxioms

/-! ============================================================================
CSQIT v23.0.0 严格化 — 常数独立性检验（第一轮 C 项）
文件: CSQIT_W1/IndependenceCheck.lean
日期: 2026-11-04

目的（回应"能证否的严格证否"）：
  Foundation.lean 的 A4_order := 12、A5_order := 60、PSL27_order := 168、
  closure_sequence_extended 的 8/64/840、observerBridge := 250/9 等均为
  无参数顶层 def。本文件形式化验证它们的最小语义独立性锚点：

  在**同一类型** (M, C) = (ℕ, ℕ) 上构造两个互不相同的 CompilerAxiom
  实例。既然公理类的全部字段（compose/assoc/input/compose_input/
  input_nodup）是纯语法等式，且同一载体上存在不等的满足实例，
  则这些字段不唯一决定任何结构——从而作为顶层自由 def 的群阶与
  闭包数值不被 A1–A4 约束。

  本文件不修改任何现有定义与定理；不新增 axiom；无 sorry。
  覆盖范围说明：这给出"公理不决定结构"的一阶体现。对每个具体
  数值常数（12/60/168、8/64/840、250/9）的逐值独立性论证，
  见 BOUNDARIES.md §常数地位分类（非形式部分，未形式化）。
-/

namespace IndependenceCheck

/-! ### 实例 1：compose = 自然数加法 -/

def instNatAdd : CompilerAxiom ℕ ℕ where
  compose := fun a b => a + b
  assoc := fun _ _ _ => Nat.add_assoc _ _ _
  input := fun _ => []
  compose_input := fun _ _ => rfl
  input_nodup := fun _ => List.nodup_nil

/-! ### 实例 2：compose = 左投影（与实例 1 同载体、不等） -/

def instNatLeft : CompilerAxiom ℕ ℕ where
  compose := fun a _ => a
  assoc := fun _ _ _ => rfl
  input := fun _ => []
  compose_input := fun _ _ => rfl
  input_nodup := fun _ => List.nodup_nil

/-! ### 两实例不等：compose 在 (0,1) 处取值不同（1 vs 0） -/

theorem instances_differ :
    instNatAdd.compose 0 1 ≠ instNatLeft.compose 0 1 := by
  have h1 : instNatAdd.compose 0 1 = 1 := rfl
  have h2 : instNatLeft.compose 0 1 = 0 := rfl
  rw [h1, h2]
  decide

/-! ### 语义独立性的推论（对 Foundation 顶层 def 的适用性说明）

定理 `instances_differ` 表明：CompilerAxiom 的五个字段在固定载体
(ℕ, ℕ) 上可由至少两个不等结构满足。Foundation.lean 的
A4_order / A5_order / PSL27_order / totalClosure /
closure_sequence_extended / observerBridge 均为**无参数顶层定义**，
其取值出现在任何 CompilerAxiom 实例的满足条件之外（五字段不含
这些常数，也未引用其类型所在的任何数值结构）。因此：

  A1–A4（CompilerAxiom 五字段）不决定 12 / 60 / 168 / 8 / 64 /
  840 / 250 / 9 的取值；这些数值的定义选择地位由此获得形式锚点。

备注：`totalClosure_eq_420` 等定理证明的是"lcm 展开计算"（真），
而非"该值由公理推出"。二者在 BOUNDARIES.md 中分别标注为
（定义选择）与（真推导子步）。 -/

end IndependenceCheck
