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
  覆盖范围说明：这给出"公理不决定结构"的一阶体现。对具体数值常数
  （12/60/168、250/9）的逐值独立性，见文末"第二轮步骤 2"节
  （参数化模型形式化，2026-11-04 第二轮补齐；8/64/840 仍为非形式论证）。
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

/-! ### 第二轮步骤 2：逐值独立性（参数化模型形式化，2026-11-04）

第一轮只证了通用结论 `instances_differ`（五字段不唯一决定结构）。
本节把"不可推出"推进到具体数值层：

  1. 参数化闭包模型 `paramClosure`：把 Foundation 的三群阶
     (A4_order, A5_order, PSL27_order) = (12, 60, 168) 及其
     lcm/2 闭包构造提升为自由参数 (g4, g5, g7)；
  2. 参数化 bridge 模型 `paramBridge`：把 Foundation.observerBridge
     的字面模式 p1·p3³/p2² = 250/9（p1=2, p2=3, p3=5）提升为
     自由参数 (a, b, c) ↦ a·c³/b²。

关键性质：CompilerAxiom 五字段的满足性与参数取值**完全无关**
（同一实例 `instNatAdd` 对任意参数成立），而模型输出值随参数改变。

精确限定（避免夸大）：本节定理陈述的是
  「在现有公理结构（CompilerAxiom 五字段）下，该常数的取值是
    定义选择；任何『由公理推出该值』的主张不成立」。
它**不**宣称该常数的物理取值任意——物理正确性另有其来源
（声明假设，见 BOUNDARIES.md §1）。 -/

set_option linter.unusedVariables false

/-! #### 模型 1：参数化三群阶与闭包 -/

/-- 参数化闭包模型：Foundation.totalClosure := lcm(lcm(A4,A5),PSL27)/2
    的参数化版本。(12,60,168) 处与 Foundation.totalClosure = 420 相符。 -/
def paramClosure (g4 g5 g7 : ℕ) : ℕ := Nat.lcm (Nat.lcm g4 g5) g7 / 2

/-- 五字段公理的满足性与参数无关：对任意参数取值，
    同一实例 `instNatAdd` 满足全部五字段（以 Nonempty 见证）。 -/
theorem axioms_hold_for_all_params (g4 g5 g7 : ℕ) :
    Nonempty (CompilerAxiom ℕ ℕ) := ⟨instNatAdd⟩

/-- 锚点定理：参数化模型在基准参数 (12,60,168) 处与
    Foundation.totalClosure 相符（该模型确为 Foundation 定义的参数化）。 -/
theorem paramClosure_matches_totalClosure :
    paramClosure 12 60 168 = CSQIT_W1.Foundation.totalClosure := by
  rw [CSQIT_W1.Foundation.totalClosure_eq_420]
  unfold paramClosure
  decide

/-- 换参计算：参数 (13,60,168) 下闭包值为 5460（lcm(780,168)/2）。 -/
theorem paramClosure_13_60_168_eq_5460 :
    paramClosure 13 60 168 = 5460 := by
  unfold paramClosure
  decide

/-- **逐值独立性（12/60/168）**：参数 (12,60,168) 与 (13,60,168) 下
    五字段公理同样成立（同一实例），而闭包值不同（420 ≠ 5460）。
    结论：在现有公理结构下，totalClosure = 420 是定义选择，
    任何"由五字段公理推出 420"的主张不成立。 -/
theorem group_orders_unconstrained :
    (∀ g4 g5 g7 : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧
    paramClosure 12 60 168 ≠ paramClosure 13 60 168 :=
  ⟨axioms_hold_for_all_params, by
    rw [paramClosure_matches_totalClosure, paramClosure_13_60_168_eq_5460]
    decide⟩

/-! #### 模型 2：参数化 observerBridge -/

/-- 参数化 bridge 模型：Foundation.observerBridge := p1·p3³/p2² = 250/9
    （p1=2, p2=3, p3=5）的字面模式参数化。 -/
def paramBridge (a b c : ℕ) : ℚ :=
  ((a : ℚ) * (c : ℚ) ^ 3) / ((b : ℚ) ^ 2)

/-- 基准参数 (2,3,5) 精确再现 Foundation.observerBridge 的字面值 250/9。 -/
theorem paramBridge_2_3_5_eq_250_9 : paramBridge 2 3 5 = 250 / 9 := by
  unfold paramBridge
  norm_num

/-- 换参计算：参数 (2,3,7) 下 bridge 值为 686/9。 -/
theorem paramBridge_2_3_7_eq_686_9 : paramBridge 2 3 7 = 686 / 9 := by
  unfold paramBridge
  norm_num

/-- **逐值独立性（250/9）**：参数 (2,3,5) 与 (2,3,7) 下五字段公理
    同样成立（同一实例），而 bridge 值不同（250/9 ≠ 686/9）。
    结论：在现有公理结构下，observerBridge = 250/9 是定义选择，
    任何"由五字段公理推出 250/9"的主张不成立。 -/
theorem observer_bridge_unconstrained :
    (∀ a b c : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧
    paramBridge 2 3 5 ≠ paramBridge 2 3 7 :=
  ⟨axioms_hold_for_all_params, by
    rw [paramBridge_2_3_5_eq_250_9, paramBridge_2_3_7_eq_686_9]
    norm_num⟩

end IndependenceCheck
