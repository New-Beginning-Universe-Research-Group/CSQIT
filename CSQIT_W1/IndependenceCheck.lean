import CSQIT_W1.CompilerAxioms
import CSQIT_W1.MinimalCost
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.IntervalCases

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

-- 层级：W1 严格（来源：本文件 `instNatAdd`/`instNatLeft` 定义）。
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
-- 层级：W1 严格（来源：本文件 `instNatAdd` 实例）。
theorem axioms_hold_for_all_params (g4 g5 g7 : ℕ) :
    Nonempty (CompilerAxiom ℕ ℕ) := ⟨instNatAdd⟩

/-- 锚点定理：参数化模型在基准参数 (12,60,168) 处与
    Foundation.totalClosure 相符（该模型确为 Foundation 定义的参数化）。 -/
-- 层级：W1 严格（来源：本文件 `paramClosure` 与 `Foundation.totalClosure_eq_420`）。
theorem paramClosure_matches_totalClosure :
    paramClosure 12 60 168 = CSQIT_W1.Foundation.totalClosure := by
  rw [CSQIT_W1.Foundation.totalClosure_eq_420]
  unfold paramClosure
  decide

/-- 换参计算：参数 (13,60,168) 下闭包值为 5460（lcm(780,168)/2）。 -/
-- 层级：W1 严格（来源：本文件 `paramClosure` 定义与 decide 计算）。
theorem paramClosure_13_60_168_eq_5460 :
    paramClosure 13 60 168 = 5460 := by
  unfold paramClosure
  decide

/-- **逐值独立性（12/60/168）**：参数 (12,60,168) 与 (13,60,168) 下
    五字段公理同样成立（同一实例），而闭包值不同（420 ≠ 5460）。
    结论：在现有公理结构下，totalClosure = 420 是定义选择，
    任何"由五字段公理推出 420"的主张不成立。 -/
-- 层级：W1 严格（来源：本文件 `axioms_hold_for_all_params` 与两处 `paramClosure` 计算）。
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
-- 层级：W1 严格（来源：本文件 `paramBridge` 定义与 norm_num）。
theorem paramBridge_2_3_5_eq_250_9 : paramBridge 2 3 5 = 250 / 9 := by
  unfold paramBridge
  norm_num

/-- 换参计算：参数 (2,3,7) 下 bridge 值为 686/9。 -/
-- 层级：W1 严格（来源：本文件 `paramBridge` 定义与 norm_num）。
theorem paramBridge_2_3_7_eq_686_9 : paramBridge 2 3 7 = 686 / 9 := by
  unfold paramBridge
  norm_num

/-- **逐值独立性（250/9）**：参数 (2,3,5) 与 (2,3,7) 下五字段公理
    同样成立（同一实例），而 bridge 值不同（250/9 ≠ 686/9）。
    结论：在现有公理结构下，observerBridge = 250/9 是定义选择，
    任何"由五字段公理推出 250/9"的主张不成立。 -/
-- 层级：W1 严格（来源：本文件 `paramBridge` 换参计算与 `axioms_hold_for_all_params`）。
theorem observer_bridge_unconstrained :
    (∀ a b c : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧
    paramBridge 2 3 5 ≠ paramBridge 2 3 7 :=
  ⟨axioms_hold_for_all_params, by
    rw [paramBridge_2_3_5_eq_250_9, paramBridge_2_3_7_eq_686_9]
    norm_num⟩

/-! ============================================================================
   第三轮任务 A：字段核实与强独立性陈述（2026-11-04）
   ============================================================================

   #### 核实结论（closure / 桥接值是否出现在 CompilerAxiom 五字段里？）

   **否。** CompilerAxiom（CSQIT_W1/CompilerAxioms.lean）的五字段为：
     compose : C → C → C
     assoc : ∀ α β γ : C, compose (compose α β) γ = compose α (compose β γ)
     input : C → List M
     compose_input : ∀ α β : C, input (compose α β) = input α ++ input β
     input_nodup : ∀ α : C, (input α).Nodup
   五字段的类型与陈述中不含任何数值常数，也不引用 Foundation 的
   totalClosure / observerBridge / inverseFineStructure / p1–p4。
   形式化核实见下方模型群：可以构造两个模型，五字段数据**逐字相同**
   （rfl），而承载的数值不同——若闭包值/桥接值真是"字段的函数"，
   这不可能。因此第二轮及第一轮"自由参数"论证的前提成立，
   且本节把陈述收紧为下述强形式。

   #### 强独立性陈述（取代第二轮 "(∀参数, Nonempty) ∧ 两值不同" 的合取写法）

   用 Σ-型把"五字段数据 + 数值"打包为 `FieldValueModel`。
   "值 = f(五字段)" 的精确形式化是决定函数
     f : CompilerAxiom ℕ ℕ → V,  f(模型.字段) = 模型.值。
   通用引理 `no_determiner` 证明：若模型族内字段相同而值不同，
   则这样的 f **不存在**——即"该值不是五字段的任何函数"。
   这严格强于第二轮的合取式：合取式只给出两值不同，
   本节排除了一切同字段决定函数。 -/

/-- **字段-值模型**：五字段实例 + 一个数值（Σ-型打包）。 -/
def FieldValueModel (V : Type) := Σ _ : CompilerAxiom ℕ ℕ, V

/-- **通用决定性引理**：设模型族 model : P → FieldValueModel V 满足
    (a) 族内所有模型的五字段相同（自由参数不出现在字段里）；
    (b) 存在两个参数使值不同。
    则不存在决定函数 f，使得对族中每个模型都有 f(字段) = 值。
    这是「该值不是五字段的任何函数」的精确 Lean 形式。 -/
-- 层级：W2 条件性（显式前提 h_fields 与 h_values；另含 W1 代数部分）。
theorem no_determiner {V P : Type} (model : P → FieldValueModel V)
    (h_fields : ∀ p q : P, (model p).1 = (model q).1)
    (p₁ p₂ : P) (h_values : (model p₁).2 ≠ (model p₂).2) :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → V, ∀ p : P, f (model p).1 = (model p).2 := by
  rintro ⟨f, hf⟩
  have e₁ := hf p₁
  have e₂ := hf p₂
  exact h_values (by rw [← e₁, ← e₂, h_fields p₁ p₂])

/-! #### 应用 1：闭包值 420（群阶 12/60/168 + lcm/2 规则） -/

-- 层级：W1 严格（来源：本文件 `paramClosure_matches_totalClosure` 与换参计算）。
theorem paramClosure_12_60_168_ne_13_60_168 :
    paramClosure 12 60 168 ≠ paramClosure 13 60 168 := by
  rw [paramClosure_matches_totalClosure, paramClosure_13_60_168_eq_5460]
  decide

/-- 闭包模型族：参数 (g4, g5, g7)，五字段恒为 instNatAdd。 -/
def closureModel (p : ℕ × ℕ × ℕ) : FieldValueModel ℕ :=
  ⟨instNatAdd, paramClosure p.1 p.2.1 p.2.2⟩

/-- **主定理 A1（12/60/168 → 420）**：闭包值不是五字段的任何函数。
    同时核实的字段事实：族内所有模型五字段逐字相同（rfl 可见）。 -/
-- 层级：W1 严格（来源：本文件 `no_determiner` 与 `paramClosure` 换参计算）。
theorem closure_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ p : ℕ × ℕ × ℕ, f (closureModel p).1 = (closureModel p).2 :=
  no_determiner closureModel (fun _ _ => rfl) (12, 60, 168) (13, 60, 168) (by
    show paramClosure 12 60 168 ≠ paramClosure 13 60 168
    exact paramClosure_12_60_168_ne_13_60_168)

/-! #### 应用 2：三个群阶槽位逐一定档 -/

/-- 逐槽位模型：只变 g4 / 只变 g5 / 只变 g7。 -/
def orderModel4 (g : ℕ) : FieldValueModel ℕ := ⟨instNatAdd, paramClosure g 60 168⟩
def orderModel5 (g : ℕ) : FieldValueModel ℕ := ⟨instNatAdd, paramClosure 12 g 168⟩
def orderModel7 (g : ℕ) : FieldValueModel ℕ := ⟨instNatAdd, paramClosure 12 60 g⟩

/-- **主定理 A2（群阶 12）**：A4_order = 12 不是五字段的任何函数。 -/
-- 层级：W1 严格（五字段与 A4 槽位的纯算术独立性）。
theorem order12_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ g : ℕ, f (orderModel4 g).1 = (orderModel4 g).2 :=
  no_determiner orderModel4 (fun _ _ => rfl) 12 13 (by
    show paramClosure 12 60 168 ≠ paramClosure 13 60 168
    exact paramClosure_12_60_168_ne_13_60_168)

/-- **主定理 A3（群阶 60）**：A5_order = 60 不是五字段的任何函数。
    换参 (12,61,168)：lcm(lcm(12,61),168)/2 = 10248/2 = 5124 ≠ 420。 -/
-- 层级：W1 严格（五字段与 A5 槽位的纯算术独立性）。
theorem order60_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ g : ℕ, f (orderModel5 g).1 = (orderModel5 g).2 :=
  no_determiner orderModel5 (fun _ _ => rfl) 60 61 (by
    show paramClosure 12 60 168 ≠ paramClosure 12 61 168
    decide)

/-- **主定理 A4（群阶 168）**：PSL27_order = 168 不是五字段的任何函数。
    换参 (12,60,169)：lcm(60,169)/2 = 10140/2 = 5070 ≠ 420。 -/
-- 层级：W1 严格（五字段与 PSL27 槽位的纯算术独立性）。
theorem order168_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ g : ℕ, f (orderModel7 g).1 = (orderModel7 g).2 :=
  no_determiner orderModel7 (fun _ _ => rfl) 168 169 (by
    show paramClosure 12 60 168 ≠ paramClosure 12 60 169
    decide)

/-! #### 应用 3：observerBridge = 250/9 -/

/-- bridge 模型族：参数 c 为 p3 槽位。 -/
def bridgeModel (c : ℕ) : FieldValueModel ℚ := ⟨instNatAdd, paramBridge 2 3 c⟩

/-- **主定理 A5（250/9）**：observerBridge 的取值不是五字段的任何函数。 -/
-- 层级：W1 严格（五字段与 bridge 槽位的纯算术独立性）。
theorem bridge_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℚ,
      ∀ c : ℕ, f (bridgeModel c).1 = (bridgeModel c).2 :=
  no_determiner bridgeModel (fun _ _ => rfl) 5 7 (by
    show paramBridge 2 3 5 ≠ paramBridge 2 3 7
    rw [paramBridge_2_3_5_eq_250_9, paramBridge_2_3_7_eq_686_9]
    norm_num)

/-! #### 应用 4：α⁻¹ = 137 + 9/250 -/

/-- α⁻¹ 参数化模型：Foundation.inverseAlpha 的公式
    p₁^p₄ + p₁^p₂ + 1 + p₂²/(p₁·p₃³) 提升为四参数 (a,b,c,d)。 -/
def paramAlphaInv (a b c d : ℕ) : ℚ :=
  ((a ^ d + a ^ b + 1 : ℕ) : ℚ) + ((b ^ 2 : ℕ) : ℚ) / ((a * c ^ 3 : ℕ) : ℚ)

/-- 基准参数 (2,3,5,7) 精确再现 137 + 9/250。 -/
-- 层级：W1 严格（来源：本文件 `paramAlphaInv` 定义与 norm_num）。
theorem paramAlphaInv_2_3_5_7_eq :
    paramAlphaInv 2 3 5 7 = 137 + 9 / 250 := by
  unfold paramAlphaInv; norm_num

/-- α⁻¹ 模型族：参数为四元组 (p1,p2,p3,p4)。 -/
def alphaModel (p : ℕ × ℕ × ℕ × ℕ) : FieldValueModel ℚ :=
  ⟨instNatAdd, paramAlphaInv p.1 p.2.1 p.2.2.1 p.2.2.2⟩

/-- **主定理 A6（α⁻¹）**：α⁻¹ 的取值不是五字段的任何函数。
    限定：给定 (基底 P, 公式) 值唯一（Foundation.inverseAlpha_eq_137_036）；
    本定理证明的是基底与公式的**选择**不被五字段公理约束——
    换基底 (2,3,7,7) 得 137 + 9/686，公理照常成立。 -/
-- 层级：W1 严格（五字段与基底/公式选择的纯算术独立性）。
theorem alpha_inv_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℚ,
      ∀ p : ℕ × ℕ × ℕ × ℕ, f (alphaModel p).1 = (alphaModel p).2 :=
  no_determiner alphaModel (fun _ _ => rfl) (2, 3, 5, 7) (2, 3, 7, 7) (by
    show paramAlphaInv 2 3 5 7 ≠ paramAlphaInv 2 3 7 7
    rw [paramAlphaInv_2_3_5_7_eq]
    unfold paramAlphaInv; norm_num)

/-! #### 应用 5：层级值 64（closure_sequence_extended 1 = 64） -/

/-- 层级模型族：参数为幂指数。closure_sequence_extended 中 64 = 2^6，
    指数 6 不出自基底 P 的任何已证结构（对比 8 = p₁³ 的注释级来源）。 -/
def levelModel (e : ℕ) : FieldValueModel ℕ := ⟨instNatAdd, (2 : ℕ) ^ e⟩

/-- **主定理 A7（64）**：层级值 64 不是五字段的任何函数。 -/
-- 层级：W1 严格（五字段与层级指数的纯算术独立性）。
theorem level64_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ e : ℕ, f (levelModel e).1 = (levelModel e).2 :=
  no_determiner levelModel (fun _ _ => rfl) 6 5 (by
    show (2 : ℕ) ^ 6 ≠ (2 : ℕ) ^ 5
    decide)

/-! ============================================================================
   第三轮任务 B：决定性图谱——Forced 档唯一性定理（2026-11-04）
   ============================================================================

   Forced 档 = 给定结构输入后取值唯一。以下定理统一取
   "∀ 满足输入条件的模型, 值 = 具体数值" 的唯一性形式：
   同一输入不能给出别的值，而非仅在 mkBase 一处成立。
   各定理所依赖的结构输入（基底/群阶/规则）自身的假设地位
   见 DETERMINACY.md 主表与任务 C 的必要性测试。 -/

section ForcedTheorems

open CSQIT_W1.MinimalCost
open CSQIT_W1.MinimalCost.WeavingBase

/-- **Forced（42）**：给定基底 P = (2,3,5,7)，e₁²−e₃ = p₁p₂p₄ = 42 唯一确定。
    既有值定理：QuantumCorrection.e1_sq_sub_e3_eq_p1p2p4（mkBase 处）。
    依赖：素基底取值——其必要性见 NecessityTest 1 反模型
    （换基底 (2,3,5,9) 则恒等式与 42 同时失效）。 -/
-- 层级：W2 条件性（显式基底前提 h₁–h₄；本文件 `identity_42_fails_on_altBase` 证明该前提必要）。
theorem forty_two_unique_of_base (B : WeavingBase)
    (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) :
    (e1 B) ^ 2 - e3 B = 42 := by
  simp only [e1, e3, h₁, h₂, h₃, h₄]
  norm_num

/-- **Forced（105）**：给定基底，p₂·p₃·p₄ = 105 唯一确定。
    既有值定理：ObserverLayering.alpha_level_n_eq_105（mkBase 处）。 -/
-- 层级：W2 条件性（显式基底前提 h₂–h₄）。
theorem one_o_five_unique_of_base (B : WeavingBase)
    (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) :
    B.p2 * B.p3 * B.p4 = 105 := by
  simp only [h₂, h₃, h₄]

/-- **Forced（289）**：给定基底，e₁² = 289 唯一确定（e₁ = 17）。
    既有值定理：Foundation.darkEnergyNum_eq_289。 -/
-- 层级：W2 条件性（显式基底前提 h₁–h₄）。
theorem two_eighty_nine_unique_of_base (B : WeavingBase)
    (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) :
    (e1 B) ^ 2 = 289 := by
  simp only [e1, h₁, h₂, h₃, h₄]
  norm_num

/-- **Forced（8）**：给定基底，p₁³ = 8 唯一确定。
    对应 Foundation.closure_sequence_extended 0 = 8 的结构来源
    （该链接为 MinimalCost §4 注释级，非形式化）。 -/
-- 层级：W2 条件性（显式基底前提 h₁ : B.p1 = 2）。
theorem eight_unique_of_base (B : WeavingBase) (h₁ : B.p1 = 2) :
    B.p1 ^ 3 = 8 := by
  simp only [h₁]
  norm_num

/-- **Forced（840）**：给定群阶 (12,60,168)，lcm = 840 唯一确定，
    且 840 = 2 · totalClosure（即 totalClosure = lcm/2 的中间步）。 -/
-- 层级：W2 条件性（显式群阶前提 h₄–h₇）。
theorem eight_forty_unique_of_orders (g4 g5 g7 : ℕ)
    (h₄ : g4 = 12) (h₅ : g5 = 60) (h₇ : g7 = 168) :
    Nat.lcm (Nat.lcm g4 g5) g7 = 840 ∧
    840 = 2 * CSQIT_W1.Foundation.totalClosure := by
  constructor
  · simp only [h₄, h₅, h₇]
    decide
  · rw [CSQIT_W1.Foundation.totalClosure_eq_420]

/-- **Forced（420）**：给定群阶 (12,60,168) 与 lcm/2 规则，
    闭包值 = 420 唯一确定（参数化模型上的唯一性形式；
    既有值定理：Foundation.totalClosure_eq_420）。 -/
-- 层级：W2 条件性（显式群阶前提 h₄–h₇）。
theorem totalClosure_unique_of_orders (g4 g5 g7 : ℕ)
    (h₄ : g4 = 12) (h₅ : g5 = 60) (h₇ : g7 = 168) :
    paramClosure g4 g5 g7 = 420 := by
  subst h₄; subst h₅; subst h₇
  exact paramClosure_matches_totalClosure

/-- **Forced（Ω_Λ 编码值）**：给定基底与群阶，
    PhysicalConnect.omega_Lambda = 289/420 唯一确定——
    分子 = darkEnergyNum = e₁²（289-unique）、
    分母 = totalClosure（420-unique）复合即得。
    既有值定理：PhysicalConnect.omega_values_exact、
    PhysicalConnect.omega_Lambda_eq_darkEnergyNum_ratio。
    限定：本档针对 289/420 这一**编码值**；
    "该分数即暗能量密度占比"的物理诠释未形式化（外置，见 DETERMINACY.md）。 -/
-- 层级：W3 层诠释（把 289/420 作为暗能量份额的编码值；另含 W2 前提 hB 与 W1 算术部分）。
theorem omega_Lambda_encoding_unique_of_base
    (B : WeavingBase) (hB : e1 B = 17) :
    ((e1 B) ^ 2 : ℚ) / ((Nat.lcm (Nat.lcm 12 60) 168 / 2 : ℕ) : ℚ) = 289 / 420 := by
  have hN : (Nat.lcm (Nat.lcm 12 60) 168 / 2 : ℕ) = 420 := by decide
  rw [hN, hB]
  norm_num

/-! #### External 档证据：H₀ 的 30/61 槽位 -/

/-- H₀ 模型族：hubbleConstant = α⁻¹·30/61 中的分子槽位参数化。
    30、61 不属于基底 P（MinimalCost 文件头诚实声明）。 -/
noncomputable def hubbleModel (k : ℕ) : FieldValueModel ℝ :=
  ⟨instNatAdd, (CSQIT_W1.Foundation.inverseFineStructure : ℝ) * (k : ℝ) / 61⟩

/-- 模型在 k=30 处精确再现 Foundation.hubbleConstant。 -/
-- 层级：W1 严格（定义展开 rfl）。
theorem hubbleModel_30_eq_hubbleConstant :
    (hubbleModel 30).2 = CSQIT_W1.Foundation.hubbleConstant := rfl

/-- **External 档定理（H₀）**：30 槽位不存在五字段决定函数——
    30→31 值变而公理照常成立。30/61 是框架外输入。 -/
-- 层级：W1 严格（五字段与 H₀ 槽位的纯算术独立性）。
theorem hubble_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℝ,
      ∀ k : ℕ, f (hubbleModel k).1 = (hubbleModel k).2 :=
  no_determiner hubbleModel (fun _ _ => rfl) 30 31 (by
    have hfs : CSQIT_W1.Foundation.inverseFineStructure = 137 + 9 / 250 := rfl
    show (CSQIT_W1.Foundation.inverseFineStructure : ℝ) * 30 / 61 ≠
         CSQIT_W1.Foundation.inverseFineStructure * 31 / 61
    rw [hfs]
    norm_num)

end ForcedTheorems

/-! ============================================================================
   第三轮任务 C：假设必要性测试（证否边界，2026-11-04）
   ============================================================================

   对每条结论，"证明什么/不证明什么"写在对应定理的 docstring 里。
   判定只用四档：反模型成立 = 该假设对该定理必要（不冗余）；
   反模型不成立（删假设定理仍真）= 该假设对该定理冗余（也是真结果）。 -/

/-! #### 必要性测试 1：素基底 {2,3,5,7}

反模型 altBase = (2,3,5,9)（9 非素数；WeavingBase 只要求正性，
故它是合法模型）。结果：42 与恒等式 e₁²−e₃ = p₁p₂p₄ 同时失效。
结论：素基底取值对 42-定理**必要**（不冗余）。 -/

def altBase : CSQIT_W1.MinimalCost.WeavingBase :=
  ⟨2, 3, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **定理**：反模型基底 (2,3,5,9) 的 e₁ = 19（W1 严格）。 -/
theorem altBase_e1_eq_19 :
    CSQIT_W1.MinimalCost.WeavingBase.e1 altBase = 19 := by
  simp [CSQIT_W1.MinimalCost.WeavingBase.e1, altBase]

/-- **定理**：反模型基底 (2,3,5,9) 的 e₃ = 309（W1 严格）。 -/
theorem altBase_e3_eq_309 :
    CSQIT_W1.MinimalCost.WeavingBase.e3 altBase = 309 := by
  simp [CSQIT_W1.MinimalCost.WeavingBase.e3, altBase]

/-- **反模型 1a**：42 在基底 (2,3,5,9) 上失效（19²−309 = 52 ≠ 42）。
    证明的是：forty_two_unique_of_base 的结论依赖基底取值。
    不证明的是：基底必须是前四个素数。 -/
-- 层级：W1 严格（来源：本文件 `altBase` 反模型与直接计算）。
theorem identity_42_fails_on_altBase :
    (CSQIT_W1.MinimalCost.WeavingBase.e1 altBase) ^ 2 -
      CSQIT_W1.MinimalCost.WeavingBase.e3 altBase ≠ 42 := by
  rw [altBase_e1_eq_19, altBase_e3_eq_309]
  norm_num

/-- **反模型 1b**：恒等式 e₁²−e₃ = p₁p₂p₄ 本身在 (2,3,5,9) 上失效
    （52 ≠ 2·3·9 = 54）。证明的是：该"恒等式"不是对一切基底成立的
    代数律，而是 {2,3,5,7} 上的数值事实（QuantumCorrection 的定理
    陈述域是 mkBase 一点，本反模型说明为什么不能推广）。
    不证明的是：不存在其他基底使类似关系成立。 -/
-- 层级：W1 严格（来源：本文件 `altBase` 反模型与直接计算）。
theorem identity_p1p2p4_fails_on_altBase :
    (CSQIT_W1.MinimalCost.WeavingBase.e1 altBase) ^ 2 -
      CSQIT_W1.MinimalCost.WeavingBase.e3 altBase ≠
      altBase.p1 * altBase.p2 * altBase.p4 := by
  rw [altBase_e1_eq_19, altBase_e3_eq_309]
  have h54 : altBase.p1 * altBase.p2 * altBase.p4 = 54 := by
    simp [altBase]
  rw [h54]
  norm_num

/-! #### 必要性测试 2：lcm 闭包规则中的 "/2"

反模型：规则换为 "/3"。结果：闭包值 280 ≠ 420。
另附**部分冗余发现**：基底中 A4_order = 12 对闭包值冗余
（lcm(60,168) = lcm(12,60,168) = 840）。 -/

/-- "/3" 规则的参数化闭包。 -/
def paramClosureDiv3 (g4 g5 g7 : ℕ) : ℕ := Nat.lcm (Nat.lcm g4 g5) g7 / 3

/-- **反模型 2a**：换 "/3" 后闭包值 280 ≠ 420。
    证明的是：totalClosure = 420 依赖 "/2" 规则选择（规则不冗余）。
    不证明的是："/2" 正确或唯一合理。 -/
-- 层级：W1 严格（来源：本文件 `paramClosureDiv3` 定义与纯算术判定）。
theorem div3_rule_gives_280_not_420 :
    paramClosureDiv3 12 60 168 = 280 ∧
    paramClosureDiv3 12 60 168 ≠ CSQIT_W1.Foundation.totalClosure := by
  constructor
  · unfold paramClosureDiv3
    decide
  · rw [CSQIT_W1.Foundation.totalClosure_eq_420]
    unfold paramClosureDiv3
    decide

/-- **反模型 2b（部分冗余，真结果）**：对闭包值而言基底元素 12 冗余——
    lcm(12,60,168) = lcm(60,168)（12 的素因子 2²·3 被 60 与 168 支配）。
    证明的是："三群阶"叙事中 A4_order 对 420/840 的取值无贡献。
    不证明的是：12 在框架其他处（如 omega 分母叙事、物理映射）冗余。 -/
-- 层级：W1 严格（`Nat.lcm` 纯计算）。
theorem lcm_redundancy_of_12 :
    Nat.lcm (Nat.lcm 12 60) 168 = Nat.lcm 60 168 := by
  decide

/-! #### 必要性测试 3：群阶取值与 Ω-和定理的联动

PhysicalConnect.cosmic_sum_eq_one：omega_b + omega_DM + omega_Lambda = 1。
分母 = totalClosure = 420，分子字面和 20 + 111 + 289 = 420。
反模型：群阶 (13,60,168) → 闭包值 5460 → Ω-和 = 420/5460 ≠ 1。 -/

/-- Ω-和的参数化：分母为自由闭包值 N。 -/
def altOmegaSum (N : ℕ) : ℚ := 20 / N + 111 / N + 289 / N

/-- **反模型 3**：Ω-和为 1 在反模型群阶上失效（420/5460 = 1/13 ≠ 1）。
    证明的是：cosmic_sum_eq_one 不是守恒原理的推论，而是数值巧合
    （分子字面和恰等于闭包值）；它依赖群阶取值。
    不证明的是：群阶必须取 12/60/168；也不证明任何真实宇宙学约束。 -/
-- 层级：W1 严格（来源：本文件 `altOmegaSum` 定义与纯算术反模型）。
theorem omega_sum_fails_on_alt_orders :
    altOmegaSum 5460 ≠ 1 := by
  unfold altOmegaSum
  norm_num

/-! ============================================================================
   第三轮任务 D：通用闭包结构层（物理无关，2026-11-04）
   ============================================================================

   把 lcm 闭包抽象为不依赖任何物理对象的一般结构，
   使 42/105 之外的结论也有独立于叙事的落点。
   作用域：任何"基底列表 + 正除数"的闭包系统。 -/

/-- **ClosureSystem**：与物理无关的闭包结构——任意基底列表 + 正除数。
    Foundation.totalClosure 与 MinimalCost.closure_N 都是
    basis = [12,60,168]、divisor = 2 的实例。 -/
structure ClosureSystem where
  basis : List ℕ
  divisor : ℕ
  divisor_pos : 0 < divisor

/-- 闭包值：基底元素 lcm 除以除数。 -/
def ClosureSystem.eval (cs : ClosureSystem) : ℕ :=
  cs.basis.foldr Nat.lcm 1 / cs.divisor

/-- **通用唯一性**：eval 由 (basis, divisor) 逐字决定——
    相同输入给出相同值，与物理诠释无关（定义层面）。 -/
-- 层级：W1 严格（rfl 定义展开）。
theorem ClosureSystem.eval_determined (cs : ClosureSystem) :
    cs.eval = cs.basis.foldr Nat.lcm 1 / cs.divisor := rfl

/-- **通用代数律（头部一致性）**：向基底添加元素 = 对该元素取 lcm。
    这是闭包系统"并入新约束"的核心律（rfl）。 -/
-- 层级：W1 严格（rfl 定义展开）。
theorem ClosureSystem.eval_cons (cs : ClosureSystem) (x : ℕ) :
    (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval
      = Nat.lcm x (cs.basis.foldr Nat.lcm 1) / cs.divisor := rfl

/-- **参数单调性（除数方向，具体判定式）**：同一基底下，
    除数按整除变大时值按整除变小（840/6 = 140 ∣ 840/2 = 420）。
    限定：此处只给出可判定实例；一般形式已在本文件第四轮任务 C 补齐
    （nat_div_div_dvd），并由下方 eval_anti_mono_divisor 接入本结构。 -/
-- 层级：W1 严格（来源：本文件 `ClosureSystem.eval` 定义与具体判定）。
theorem ClosureSystem.eval_anti_mono_concrete :
    ([12, 60, 168].foldr Nat.lcm 1) / 6 ∣ ([12, 60, 168].foldr Nat.lcm 1) / 2 := by
  decide

/-- **最小基（具体判定）**：canonical 系统（basis=[12,60,168], /2）
    的最小基为 {60,168}：去 12 值不变（冗余），去 60 或去 168 值变。
    四条定理均为 decide 可判定实例，与物理叙事无关。 -/
def canonicalClosureSystem : ClosureSystem := ⟨[12, 60, 168], 2, by norm_num⟩

/-- **定理**：canonical 闭包系统（[12,60,168], ÷2）的值恰为 420（W1 严格）。 -/
theorem canonicalClosureSystem_eval_eq_420 :
    canonicalClosureSystem.eval = 420 := by
  show [12, 60, 168].foldr Nat.lcm 1 / 2 = 420
  decide

/-- **定理**：去掉 12 后闭包值仍为 420（W1 严格）。 -/
theorem drop12_eval_eq_420 :
    (⟨[60, 168], 2, by norm_num⟩ : ClosureSystem).eval = 420 := by
  show [60, 168].foldr Nat.lcm 1 / 2 = 420
  decide

/-- **定理**：去掉 60 后闭包值不再是 420（W1 严格）。 -/
theorem drop60_eval_ne_420 :
    (⟨[12, 168], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420 := by
  show [12, 168].foldr Nat.lcm 1 / 2 ≠ 420
  decide

/-- **定理**：去掉 168 后闭包值不再是 420（W1 严格）。 -/
theorem drop168_eval_ne_420 :
    (⟨[12, 60], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420 := by
  show [12, 60].foldr Nat.lcm 1 / 2 ≠ 420
  decide

/-- 最小基结论的打包陈述：{60,168} 是该闭包值的基底中
    "去掉任一元素都改变值"的最小（按包含意义）子基。
    证明：四条具体判定直接复合。 -/
-- 层级：W1 严格（来源：本文件四条 canonical 判定定理的复合）。
theorem canonicalClosure_minimal_basis :
    canonicalClosureSystem.eval = 420 ∧
    (⟨[60, 168], 2, by norm_num⟩ : ClosureSystem).eval = 420 ∧
    (⟨[12, 168], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420 ∧
    (⟨[12, 60], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420 :=
  ⟨canonicalClosureSystem_eval_eq_420, drop12_eval_eq_420,
   drop60_eval_ne_420, drop168_eval_ne_420⟩

/-! ============================================================================
   第四轮任务 A：基底分类——使 e₁²−e₃ = p₁p₂p₄ 成立的基底（2026-11-04）
   ============================================================================

   背景（第三轮确证）：{2,3,5,7} 上 e₁²−e₃ = 17²−247 = 42 = 2·3·7，
   但换基底 (2,3,5,9) 得 52 ≠ 54，故这不是代数恒等式。本节把它升级为
   **分类定理**：在有序四元正基底上，谓词 SatisfiesQ 何时成立。

   证明什么：① 通用代数刻画（SatisfiesQ ↔ 二次方程，真证明，ring）；
   ② 根界不等式 a ≤ |K|+|M|（真证明，非枚举）；
   ③ [1,12]⁴ 范围内的**完整**解集（decide 只用于该有限可判定命题，
   范围在定理名与陈述中写明）。
   不证明什么：基底选择本身有来源（基底仍是定义选择）；全局解集有限
   ——存在范围外解（已举证实例 sols_outside_range），故"超过阈值无解"
   的全局宣称不成立，本节只给"固定 (b,c,d) 时 a 的根界"这一真命题。 -/

/-- **四元有序正基底上的分类谓词**：e₁²−e₃ = p₁·p₂·p₄（ℕ 截断减法）。
    对正元素它忠实地编码 ℤ 等式 e₁² = e₃ + p₁p₂p₄（见 satisfiesQ_iff_nat_add）。 -/
def SatisfiesQ (a b c d : ℕ) : Prop :=
  (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * b * d

/-- 正元素下 ℕ 截断减法无损：SatisfiesQ ↔ e₁² = e₃ + p₁p₂p₄（ℕ 加法等式）。 -/
-- 层级：W2 条件性（显式正性前提 h : 0 < a·b·d）。
theorem satisfiesQ_iff_nat_add (a b c d : ℕ) (h : 0 < a * b * d) :
    SatisfiesQ a b c d ↔
      (a + b + c + d) ^ 2 = a * b * c + a * b * d + a * c * d + b * c * d + a * b * d := by
  constructor
  · intro hEq; unfold SatisfiesQ at hEq; omega
  · intro hEq; unfold SatisfiesQ; omega

/-- SatisfiesQ 的可判定实例（供枚举过滤使用）。 -/
instance instDecidableSatisfiesQ (a b c d : ℕ) : Decidable (SatisfiesQ a b c d) :=
  inferInstanceAs (Decidable
    ((a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * b * d))

/-- ℕ 层二次刻画（全项非负，避免减法）：
    e₁² = e₃ + p₁p₂p₄ ↔ a² + (b+c+d)² + 2(b+c+d)a = (bc+2bd+cd)a + bcd。
    纯 ring 恒等式（ℕ 交换半环上双向成立）。 -/
-- 层级：W1 严格（ℕ 交换半环上的纯代数等价，ring 证明）。
theorem nat_quad_char (a b c d : ℕ) :
    (a + b + c + d) ^ 2 = a * b * c + 2 * (a * b * d) + a * c * d + b * c * d ↔
    a * a + (b + c + d) ^ 2 + 2 * (b + c + d) * a = (b * c + 2 * (b * d) + c * d) * a + b * c * d := by
  constructor
  · intro h
    have key : a*b*c + 2*(a*b*d) + a*c*d + b*c*d
        = (b*c + 2*(b*d) + c*d)*a + b*c*d := by ring
    have expand : (a + b + c + d) ^ 2 = a*a + (b + c + d) ^ 2 + 2*(b + c + d)*a := by ring
    rw [← key, ← expand]
    exact h
  · intro h
    have key : a*b*c + 2*(a*b*d) + a*c*d + b*c*d
        = (b*c + 2*(b*d) + c*d)*a + b*c*d := by ring
    have expand : (a + b + c + d) ^ 2 = a*a + (b + c + d) ^ 2 + 2*(b + c + d)*a := by ring
    rw [expand, key]
    exact h

/-! #### ℤ 层：二次方程刻画与韦达结构

固定 (b,c,d)，方程是 a 的首一二次式 a² − K·a + M = 0：
  K(b,c,d) = bc + 2bd + cd − 2b − 2c − 2d（两根之和）
  M(b,c,d) = (b+c+d)² − bcd（两根之积）
这给出两条**真证明**（非枚举）的通用结论：解的韦达配对与根界。 -/

/-- 二次方程的 a-系数（两根之和）：K = bc + 2bd + cd − 2(b+c+d)。 -/
def K4 (b c d : ℤ) : ℤ := b*c + 2*(b*d) + c*d - 2*(b + c + d)

/-- 二次方程的常数项（两根之积）：M = (b+c+d)² − bcd。 -/
def M4 (b c d : ℤ) : ℤ := (b + c + d) ^ 2 - b*c*d

/-- **通用代数刻画（真证明，ring）**：对任意整数（无需正性），
    e₁² = e₃ + abd ↔ a² + M(b,c,d) = K(b,c,d)·a。 -/
-- 层级：W1 严格（对任意整数的纯代数等价，ring 证明）。
theorem quad_char_int (a b c d : ℤ) :
    (a + b + c + d) ^ 2 = a*b*c + 2*(a*b*d) + a*c*d + b*c*d ↔
    a*a + M4 b c d = K4 b c d * a := by
  constructor
  · intro h
    unfold M4 K4
    linear_combination h
  · intro h
    unfold M4 K4 at h
    linear_combination h

/-- **韦达配对（真证明）**：若 a 是根，则 a′ = K(b,c,d) − a 也是根。
    这说明固定 (b,c,d) 时解成对出现，是范围外仍有解的结构原因。 -/
-- 层级：W2 条件性（显式方程前提 h；另含 W1 代数恒等式部分）。
theorem vieta_partner (a b c d : ℤ) (h : a*a + M4 b c d = K4 b c d * a) :
    (K4 b c d - a)*(K4 b c d - a) + M4 b c d = K4 b c d * (K4 b c d - a) := by
  unfold M4 K4 at h ⊢
  linear_combination h

/-- **根界不等式（真证明，非枚举）**：正元素下，
    满足二次刻画的 a 必有 a ≤ |K(b,c,d)| + |M(b,c,d)|。
    证明：a(a−K) = −M；若 a > K 则 a−K ≥ 1，故 −M ≥ a；否则 a ≤ K ≤ |K|。
    证明的是：固定 (b,c,d) 后 a 只能取有限多个值。
    不证明的是：全局解集有限——(b,c,d) 无界时根界随之无界。 -/
-- 层级：W2 条件性（显式正性前提 ha–hd 与方程前提 h）。
theorem a_le_abs_K_plus_abs_M {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a*a + M4 b c d = K4 b c d * a) :
    a ≤ |K4 b c d| + |M4 b c d| := by
  unfold M4 K4 at h ⊢
  have h2 : a * (a - (b*c + 2*(b*d) + c*d - 2*(b+c+d))) = -((b+c+d) ^ 2 - b*c*d) := by
    linear_combination h
  by_cases hK : a ≤ b*c + 2*(b*d) + c*d - 2*(b+c+d)
  · calc a ≤ b*c + 2*(b*d) + c*d - 2*(b+c+d) := hK
      _ ≤ |b*c + 2*(b*d) + c*d - 2*(b+c+d)| := le_abs_self _
      _ ≤ |b*c + 2*(b*d) + c*d - 2*(b+c+d)| + |(b+c+d) ^ 2 - b*c*d| :=
        by linarith [abs_nonneg ((b+c+d) ^ 2 - b*c*d)]
  · have h1 : 1 ≤ a - (b*c + 2*(b*d) + c*d - 2*(b+c+d)) := by omega
    have hp : 0 ≤ a * (a - (b*c + 2*(b*d) + c*d - 2*(b+c+d)) - 1) :=
      mul_nonneg (le_of_lt ha) (by linarith)
    have hexpand : a * (a - (b*c + 2*(b*d) + c*d - 2*(b+c+d)) - 1)
        = a * (a - (b*c + 2*(b*d) + c*d - 2*(b+c+d))) - a := by ring
    have hM : a ≤ -((b+c+d) ^ 2 - b*c*d) := by linarith
    calc a ≤ -((b+c+d) ^ 2 - b*c*d) := hM
      _ ≤ |(b+c+d) ^ 2 - b*c*d| := by
            rw [← abs_neg ((b+c+d) ^ 2 - b*c*d)]; exact le_abs_self _
      _ ≤ |b*c + 2*(b*d) + c*d - 2*(b+c+d)| + |(b+c+d) ^ 2 - b*c*d| :=
        by linarith [abs_nonneg (b*c + 2*(b*d) + c*d - 2*(b+c+d))]

/-! #### 有限范围真枚举：[1,12]⁴ 内的完整解集

`solsUpTo N` 是可计算定义：四重枚举 1..N，过滤 SatisfiesQ。
范围在定理名中写明（N = 12，即 [1,12]⁴）。decide 只用于比较
"计算出的枚举列表 = 字面量列表"这一**有限可判定命题**，
不掩盖任何通用缺口——通用缺口由上面的 quad_char_int /
a_le_abs_K_plus_abs_M 的真证明承担。 -/

/-- 枚举 [1,N]⁴ 内所有满足 SatisfiesQ 的有序四元组（可计算定义）。 -/
def solsUpTo (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun a =>
    (List.range N).flatMap fun b =>
      (List.range N).flatMap fun c =>
        (List.range N).filterMap fun d =>
          if SatisfiesQ (a + 1) (b + 1) (c + 1) (d + 1) then
            some (a + 1, b + 1, c + 1, d + 1)
          else none

/-- **完整解集定理（范围 [1,12]⁴）**：范围内恰有 36 个解，
    构成 7 个多重集族，每族 = 第 3 位固定 + 剩余三元在 (p₁,p₂,p₄) 位的全部相异排列：
    · {1,3,11,12}：p₃=3，{1,11,12} 的排列（6 解）
    · {2,3,5,7}：p₃=5，{2,3,7} 的排列（6 解）——含原基底 (2,3,5,7)
    · {2,3,5,10}：p₃=5，{2,3,10} 的排列（6 解）
    · {2,3,6,7}：p₃=7，{2,3,6} 的排列（6 解）
    · {2,3,7,12}：p₃=12，{2,3,7} 的排列（6 解）
    · {1,2,9,9}：p₃=1，{2,9,9} 的排列（3 解，9 重复）
    · {2,4,4,6}：p₃=6，{2,4,4} 的排列（3 解，4 重复）
    **结论如实**：{2,3,5,7} 在 [1,12]⁴ 内**不唯一**——还有 6 个族。
    证明的是：该数值关系在范围内的全部成立点。不证明的是：基底选择有来源。 -/
-- 层级：W1 严格（来源：本文件 `solsUpTo` 定义与 [1,12]⁴ 有限枚举）。
theorem solsUpTo_12_eq :
    solsUpTo 12 =
      [(1, 11, 3, 12), (1, 12, 3, 11), (2, 3, 5, 7), (2, 3, 5, 10), (2, 3, 7, 6),
       (2, 3, 12, 7), (2, 4, 6, 4), (2, 6, 7, 3), (2, 7, 5, 3), (2, 7, 12, 3),
       (2, 9, 1, 9), (2, 10, 5, 3), (3, 2, 5, 7), (3, 2, 5, 10), (3, 2, 7, 6),
       (3, 2, 12, 7), (3, 6, 7, 2), (3, 7, 5, 2), (3, 7, 12, 2), (3, 10, 5, 2),
       (4, 2, 6, 4), (4, 4, 6, 2), (6, 2, 7, 3), (6, 3, 7, 2), (7, 2, 5, 3),
       (7, 2, 12, 3), (7, 3, 5, 2), (7, 3, 12, 2), (9, 2, 1, 9), (9, 9, 1, 2),
       (10, 2, 5, 3), (10, 3, 5, 2), (11, 1, 3, 12), (11, 12, 3, 1),
       (12, 1, 3, 11), (12, 11, 3, 1)] := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 4000000 in
  decide

/-! #### 桥接与族验证 -/

/-- **谓词 ↔ 二次刻画（ℕ 层桥接，正元素）**：把 SatisfiesQ 接到
    nat_quad_char 的二次形式。证明的是：枚举的对象与韦达分析的
    对象是同一谓词。不证明的是：任何数值结论。 -/
-- 层级：W2 条件性（显式正性前提 ha–hd；另含 W1 代数桥接部分）。
theorem satisfiesQ_iff_quad (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    SatisfiesQ a b c d ↔
      a * a + (b + c + d) ^ 2 + 2 * (b + c + d) * a
        = (b * c + 2 * (b * d) + c * d) * a + b * c * d := by
  have h2 : (a + b + c + d) ^ 2 = a * b * c + 2 * (a * b * d) + a * c * d + b * c * d ↔
            (a + b + c + d) ^ 2
              = a * b * c + a * b * d + a * c * d + b * c * d + a * b * d := by
    constructor <;> intro hEq <;> omega
  rw [satisfiesQ_iff_nat_add a b c d (Nat.mul_pos (Nat.mul_pos ha hb) hd), ← h2, nat_quad_char]

/-- 族代表点验证（7 族各一，norm_num；全部已含于 solsUpTo_12_eq 的列表）：
    原基底 (2,3,5,7) = MinimalCost.mkBase 的编码也在其中（差值 = 42 = p₁p₂p₄）。 -/
-- 层级：W1 严格（来源：本文件 `SatisfiesQ` 定义与直接计算）。
theorem sat_family_2_3_5_7 : SatisfiesQ 2 3 5 7 := by unfold SatisfiesQ; norm_num
/-- **定理**：族代表点 (2,3,5,10) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sat_family_2_3_5_10 : SatisfiesQ 2 3 5 10 := by unfold SatisfiesQ; norm_num
/-- **定理**：族代表点 (2,3,7,6) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sat_family_2_3_7_6 : SatisfiesQ 2 3 7 6 := by unfold SatisfiesQ; norm_num
/-- **定理**：族代表点 (2,3,12,7) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sat_family_2_3_12_7 : SatisfiesQ 2 3 12 7 := by unfold SatisfiesQ; norm_num
/-- **定理**：族代表点 (1,11,3,12) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sat_family_1_3_11_12 : SatisfiesQ 1 11 3 12 := by unfold SatisfiesQ; norm_num
/-- **定理**：族代表点 (2,9,1,9) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sat_family_2_9_1_9 : SatisfiesQ 2 9 1 9 := by unfold SatisfiesQ; norm_num
/-- **定理**：族代表点 (2,4,6,4) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sat_family_2_4_6_4 : SatisfiesQ 2 4 6 4 := by unfold SatisfiesQ; norm_num

/-- **范围外解实例（如实列出，证明全局解集不有限）**：
    (17,2,7,3)、(60,3,5,7)、(42,2,5,7) 均满足 SatisfiesQ，
    各分量超出 [1,12]。它们分别是范围内解 (6,2,7,3)、(2,3,5,7)、(3,2,5,7)
    的韦达配对根（vieta_partner 的具体体现）。
    证明的是：范围外仍有解（"阈值之外无解"不成立）。
    不证明的是：解集的完整范围外分类（未做，超出本轮范围）。 -/
-- 层级：W1 严格（来源：本文件 `SatisfiesQ` 定义与直接计算）。
theorem sols_outside_range_17_2_7_3 : SatisfiesQ 17 2 7 3 := by unfold SatisfiesQ; norm_num
/-- **定理**：范围外解 (60,3,5,7) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sols_outside_range_60_3_5_7 : SatisfiesQ 60 3 5 7 := by unfold SatisfiesQ; norm_num
/-- **定理**：范围外解 (42,2,5,7) 满足 SatisfiesQ（W1 严格，直接计算）。 -/
theorem sols_outside_range_42_2_5_7 : SatisfiesQ 42 2 5 7 := by unfold SatisfiesQ; norm_num

/-! #### 顺带查证（第三轮遗留）：别的三元乘积

若不指定乘积必须是 p₁p₂p₄，而允许 e₁²−e₃ 等于**任意**三元乘积
（p₁p₂p₃ / p₁p₂p₄ / p₁p₃p₄ / p₂p₃p₄ 之一），解集更大。
只在有限范围内做（[1,12]⁴），给出计数定理；完整列表未列出（如实说明）。 -/

/-- 弱化谓词：e₁²−e₃ 等于四个三元乘积之一。 -/
def SatisfiesAnyQ (a b c d : ℕ) : Prop :=
  (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * b * c ∨
  (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * b * d ∨
  (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * c * d ∨
  (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = b * c * d

/-- SatisfiesAnyQ 的可判定实例（供枚举过滤使用）。 -/
instance instDecidableSatisfiesAnyQ (a b c d : ℕ) : Decidable (SatisfiesAnyQ a b c d) :=
  inferInstanceAs (Decidable
    ((a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * b * c ∨
     (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * b * d ∨
     (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = a * c * d ∨
     (a + b + c + d) ^ 2 - (a * b * c + a * b * d + a * c * d + b * c * d) = b * c * d))

/-- 枚举 [1,N]⁴ 内所有满足 SatisfiesAnyQ 的有序四元组（可计算定义）。 -/
def solsAnyUpTo (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun a =>
    (List.range N).flatMap fun b =>
      (List.range N).flatMap fun c =>
        (List.range N).filterMap fun d =>
          if SatisfiesAnyQ (a + 1) (b + 1) (c + 1) (d + 1) then
            some (a + 1, b + 1, c + 1, d + 1)
          else none

/-- **弱化谓词计数（范围 [1,12]⁴）**：144 个有序解。
    证明的是：范围内该弱关系的成立点总数。
    不证明的是：完整列表与族结构（未做——如实说明，非"做不出"层级缺口，
    属本轮范围的取舍）。 -/
-- 层级：W1 严格（来源：本文件 `solsAnyUpTo` 定义与 [1,12]⁴ 有限枚举）。
theorem solsAnyUpTo_12_count : (solsAnyUpTo 12).length = 144 := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 4000000 in
  decide

/-! ============================================================================
   第四轮任务 B：把「数值巧合」升级为可检验的等价陈述（2026-11-04）
   ============================================================================

   已知：Ω 三分子 (20, 111, 289) 固定时，和 = 1 依赖闭包恰为 420
   （20+111+289 = 420）；群阶换 (13,60,168) 时闭包 5460、Ω-和 1/13 ≠ 1
   （第三轮 altOmegaSum_5460_ne_one）。
   本节给出精确等价：**分子固定时**，Ω-和 = 1 ↔ 闭包 = 分子之和；
   并如实给出反例说明：跨分子族，"和 = 1" 单独**不**刻画 420。 -/

/-- **一般充要条件（ℚ 域，真证明）**：对任意分子 (a,b,c) 与正分母 N，
    a/N + b/N + c/N = 1 ↔ N = a + b + c。
    这就是「和为 1」的全部内容：它把 N 钉在分子和上，仅此而已。 -/
-- 层级：W2 条件性（显式正性前提 hN : 0 < N）。
theorem frac_sum_eq_one_iff (a b c N : ℕ) (hN : 0 < N) :
    ((a : ℚ) / N + (b : ℚ) / N + (c : ℚ) / N = 1) ↔ N = a + b + c := by
  have hNq : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hsum : ((a : ℚ) / N + (b : ℚ) / N + (c : ℚ) / N)
      = ((a + b + c : ℕ) : ℚ) / ((N : ℕ) : ℚ) := by
    field_simp
    push_cast
    ring
  rw [hsum]
  constructor
  · intro h
    exact_mod_cast ((div_eq_one_iff_eq hNq).mp h).symm
  · intro h
    subst h
    exact div_self (by exact_mod_cast ne_of_gt hN)

/-- **主等价定理（任务 B）**：分子固定为 CSQIT 的 (20, 111, 289) 时，
    Ω-和 = 1 ↔ 闭包值 = 420。前提明确：hN : 0 < N（分母为正）。
    证明什么：等价成立，且等价的数值内容恰为 20+111+289 = 420 这一等式。
    不证明什么：① 分子 (20,111,289) 本身的取值来源（它们是定义选择，
    见第三轮逐值独立性）；② 跨分子族的刻画力——见下方反例。 -/
-- 层级：W2 条件性（显式正性前提 hN : 0 < N）。
theorem altOmegaSum_eq_one_iff (N : ℕ) (hN : 0 < N) :
    altOmegaSum N = 1 ↔ N = 420 := by
  unfold altOmegaSum
  have hNq : ((N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hsum : (20 : ℚ) / N + 111 / N + 289 / N = 420 / ((N : ℕ) : ℚ) := by
    field_simp
    norm_num
  rw [hsum]
  constructor
  · intro h
    have h2 := (div_eq_one_iff_eq hNq).mp h
    exact_mod_cast h2.symm
  · intro h
    have hq2 : ((N : ℕ) : ℚ) = 420 := by rw [h]; norm_num
    rw [hq2]
    norm_num

/-- **反例（如实陈述等价的边界）**：换一组分子 (1,1,1)，N = 3 ≠ 420
    同样给出和 = 1。故「Ω-和 = 1」单独不刻画闭包 420；
    等价必须以分子固定（且分子和 = 420）为前提。
    证明的是：等价的适用范围。不证明的是：任何物理结论。 -/
-- 层级：W1 严格（本文件 `altOmegaSum` 定义的纯算术反例）。
theorem omega_sum_one_with_N_ne_420 :
    ((1 : ℚ) / 3 + 1 / 3 + 1 / 3 = 1) ∧ (3 : ℕ) ≠ 420 := by
  constructor <;> norm_num

/-- 与 PhysicalConnect.cosmic_sum_eq_one 的对接说明（定理层面）：
    取 N = totalClosure = 420（paramClosure_matches_totalClosure 锚定），
    altOmegaSum 420 = 1 即 cosmic_sum_eq_one 的 ℚ 版本
    （PhysicalConnect 版本在 ℝ 上，分子同值 20/111/289）。 -/
-- 层级：W1 严格（来源：本文件 `altOmegaSum` 定义，纯 ℚ 算术）。
theorem altOmegaSum_420_eq_one : altOmegaSum 420 = 1 := by
  unfold altOmegaSum
  norm_num

/-! ============================================================================
   第四轮任务 C：一般整除单调定理（补第三轮欠账）（2026-11-04）
   ============================================================================

   第三轮只留了可判定实例 `eval_anti_mono_concrete`。本节给出一般形式：
   商在整除链上的反单调性。这是闭包规则（除数）单调性的地基。

   边界条件（如实写明）：
   · d₁ = 0 → d₁ ∣ d₂ 迫使 d₂ = 0 → d₂ ∣ L 迫使 L = 0 → 两商均为 0，
     而 0 ∣ 0 成立，定理仍真；
   · d₂ = 0（d₁ > 0）→ L = 0 → L/d₂ = 0 = L/d₁，仍真；
   · 一般情形 d₁ > 0 且 k > 0（d₂ = d₁·k）时走真正的商计算。 -/

/-- **一般整除反单调定理**：d₁ ∣ d₂ → d₂ ∣ L → L/d₂ ∣ L/d₁（ℕ 全域，含边界）。 -/
-- 层级：W2 条件性（显式整除前提 h₁、h₂）。
theorem nat_div_div_dvd (d₁ d₂ L : ℕ) (h₁ : d₁ ∣ d₂) (h₂ : d₂ ∣ L) :
    L / d₂ ∣ L / d₁ := by
  obtain ⟨m, rfl⟩ := h₂
  obtain ⟨k, rfl⟩ := h₁
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · simp
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hdk : 0 < d₁ * k := Nat.mul_pos hd₁ hk
      have eL : (d₁ * k) * m / (d₁ * k) = m :=
        Nat.mul_div_cancel_left m hdk
      have eR : (d₁ * k) * m / d₁ = k * m := by
        rw [Nat.mul_assoc]
        exact Nat.mul_div_cancel_left _ hd₁
      rw [eL, eR]
      exact ⟨k, Nat.mul_comm k m⟩

/-- 保守性推论：闭包规则下，更大的除数给出（整除意义下）更小的闭包值。
    即 eval(除数 d) = L/d 关于 d 反单调——这是第三轮
    eval_anti_mono_concrete 的一般化，不再限于具体数值。 -/
-- 层级：W2 条件性（显式前提 h₁、h₂、hL）。
theorem nat_div_div_dvd_corollary (d₁ d₂ L : ℕ) (h₁ : d₁ ∣ d₂) (h₂ : d₂ ∣ L)
    (hL : L ≠ 0) : L / d₂ ∣ L / d₁ ∧ L / d₂ ≤ L / d₁ := by
  obtain ⟨t, ht⟩ := h₁
  obtain ⟨c, rfl⟩ := h₂
  have hd2 : d₂ ≠ 0 := by
    rintro rfl
    exact hL (Nat.zero_mul c)
  have hd1 : 0 < d₁ := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0] at ht
    exact hd2 (ht.trans (Nat.zero_mul t)))
  have hle : d₁ ≤ d₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hd2) ⟨t, ht⟩
  exact ⟨nat_div_div_dvd d₁ d₂ (d₂ * c) ⟨t, ht⟩ ⟨c, rfl⟩, Nat.div_le_div_left hle hd1⟩

/-! ============================================================================
   第四轮任务 D：通用层收尾——两条非平凡通用引理（2026-11-04）
   ============================================================================

   D1：基底扩张单调性（cs.eval ≤ 并入 x 后的 eval）——用 lcm 上界 + 除法保序。
   D2：除数反单调的一般形式（消费任务 C 的 nat_div_div_dvd），取代
       第三轮"只留可判定实例"的欠账。
   证明什么：这两条是纯代数性质，与物理叙事无关，对一切 ClosureSystem 成立。
   不证明什么：任何基底/除数的取值来源。 -/

/-- **D1 基底扩张单调性**：向基底并入新元素 x（x > 0），闭包值不减（≤）。
    证明：fold(l) ∣ lcm x fold(l)，fold > 0 时由 x > 0 ∧ fold > 0 得
    lcm > 0（Nat.lcm_ne_zero）→ fold ≤ lcm（Nat.le_of_dvd），
    再由除法对被除数保序；fold = 0 时直接 zero_le。
    前提如实写明：x = 0 时结论**失效**（lcm 0 fold = 0 会减小闭包值），
    故需要正性假设。 -/
-- 层级：W2 条件性（显式正性前提 hx : 0 < x；x = 0 时结论失效）。
theorem ClosureSystem.eval_mono_cons (cs : ClosureSystem) (x : ℕ) (hx : 0 < x) :
    cs.eval ≤ (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval := by
  have h1 : cs.basis.foldr Nat.lcm 1 ≤ Nat.lcm x (cs.basis.foldr Nat.lcm 1) := by
    rcases Nat.eq_zero_or_pos (cs.basis.foldr Nat.lcm 1) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hlcm_pos : 0 < Nat.lcm x (cs.basis.foldr Nat.lcm 1) :=
        Nat.pos_of_ne_zero
          (Nat.lcm_ne_zero (ne_of_gt hx) (ne_of_gt hpos))
      exact Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right x (cs.basis.foldr Nat.lcm 1))
  calc cs.eval = cs.basis.foldr Nat.lcm 1 / cs.divisor := rfl
    _ ≤ Nat.lcm x (cs.basis.foldr Nat.lcm 1) / cs.divisor := Nat.div_le_div_right h1
    _ = (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval :=
      (ClosureSystem.eval_cons cs x).symm

/-- **D2 除数反单调（一般形式）**：整除链 divisor ∣ d ∣ L 上，
    L/d ∣ L/divisor——第三轮 eval_anti_mono_concrete（840/6 ∣ 840/2）
    的一般化。前提如实写明：需要 d 整除基底 lcm（d = 6 ∣ 840 型）；
    不整除 L 的 d 无此结论（如 840/9 = 93 ∤ 840/3 = 280）。 -/
-- 层级：W2 条件性（显式前提 h₁、h₂、hd；另含 W1 整除计算部分）。
theorem ClosureSystem.eval_anti_mono_divisor (cs : ClosureSystem) (d : ℕ)
    (h₁ : cs.divisor ∣ d) (h₂ : d ∣ cs.basis.foldr Nat.lcm 1) (hd : 0 < d) :
    (⟨cs.basis, d, hd⟩ : ClosureSystem).eval ∣ cs.eval := by
  show (cs.basis.foldr Nat.lcm 1) / d ∣ (cs.basis.foldr Nat.lcm 1) / cs.divisor
  exact nat_div_div_dvd cs.divisor d (cs.basis.foldr Nat.lcm 1) h₁ h₂

/-- D2 的具体回放：canonical 系统（÷2）与 ÷6：840/6 = 140 ∣ 840/2 = 420，
    与第三轮可判定实例一致（该实例保留作交叉验证）。 -/
-- 层级：W1 严格（来源：本文件 `eval_anti_mono_divisor` 与 canonical 实例）。
theorem ClosureSystem.eval_anti_mono_divisor_canonical :
    (⟨[12, 60, 168], 6, by norm_num⟩ : ClosureSystem).eval
      ∣ canonicalClosureSystem.eval := by
  show ([12, 60, 168].foldr Nat.lcm 1) / 6 ∣ ([12, 60, 168].foldr Nat.lcm 1) / 2
  exact ClosureSystem.eval_anti_mono_divisor canonicalClosureSystem 6
    (by decide) (by decide) (by norm_num)

/-! ============================================================================
   第五轮：宇宙基元的形式化——(2,3,5,7) 是最小素数解（2026-11-05）
   ============================================================================

   第四轮如实报告了"{2,3,5,7} 不是唯一解"。但唯一性从来不是正确的问法：
   物理上要的是**基元的选择原理**。本节把 "{2,3,5,7} 是最小素数解" 形式化：

   1. **全局定理（真证明，无范围限制）**：在全部全素数四元组中，
      (2,3,5,7) 是 SatisfiesQ 的字典序最小解——任何字典序更小的
      素数四元组逐槽位被排除（每槽位导出二次方程矛盾，非枚举）；
   2. **范围定理（decide，范围在名与陈述中写明）**：[1,12]⁴ 内全素数解
      恰为 {2,3,5,7} 的六个排列（c 槽固定为 5——RHS 排除 c 槽）；
   3. **WeavingBase 衔接**：最小性接到 MinimalCost 的基底类型上。

   证明什么：在"取最小素数解"这一选择原理下，基元输出唯一且为 (2,3,5,7)；
   最小性是可检验的数学性质（定理，非枚举伪装）。
   不证明什么：
   · "宇宙必然取最小素数解"——选择原理本身是诠释/声明假设
     （进 DETERMINACY 的假设清单，不是本文件能证明的对象）；
   · 全素数解的**全局唯一性**——只证最小性 + [1,12]⁴ 内唯一性；
     范围外是否存在其他全素数解未排除（韦达配对不保素性，
     但也未证范围外无素数解，不虚报）；
   · 不证明基底选择"有必然来源"——最小性刻画把纯定义选择升级为
     "定义选择 + 可检验数学刻画"，不是必然性证明。 -/

/-! #### 情形排除引理（全局真证明，二次方程矛盾法）

思路：设全素数解字典序小于 (2,3,5,7)。素数 ≥ 2，故 a = 2；
b < 3 → b = 2；或 b = 3 且 c < 5 → c ∈ {2,3}；或 c = 5 且 d < 7 → d ∈ {2,3,5}。
每情形把 SatisfiesQ 展开为二次方程，用"平方和 ≥ 交叉项"的不等式导出矛盾。 -/

/-- 情形 A：a = b = 2 无解（**无需素性**，任意 c,d）。
    (4+c+d)² = 4c+8d+4cd ⟹ c²+d²+4c+16 = 2cd；
    而 c²+d² ≥ 2cd（(c−d)² ≥ 0），故 4c+16 ≤ 0，矛盾。 -/
-- 层级：W1 严格（无前提，对任意 c d 的二次不等式论证）。
theorem no_sol_22 (c d : ℕ) : ¬ SatisfiesQ 2 2 c d := by
  intro h
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    unfold SatisfiesQ at h
    have e : (2 + 2 + c + 0) ^ 2 = c * c + 8 * c + 16 := by ring
    omega
  · rw [satisfiesQ_iff_nat_add 2 2 c d
      (Nat.mul_pos (by norm_num : (0:ℕ) < 2 * 2) hd0)] at h
    have hz : (((2:ℤ) + 2 + (c:ℤ) + (d:ℤ))^2 : ℤ) =
        ((2:ℤ) * 2 * (c:ℤ) + (2:ℤ) * 2 * (d:ℤ) + (2:ℤ) * (c:ℤ) * (d:ℤ) +
          (2:ℤ) * (c:ℤ) * (d:ℤ) + (2:ℤ) * 2 * (d:ℤ)) := by exact_mod_cast h
    have key : ((c:ℤ))^2 + ((d:ℤ))^2 + 16 + 4 * (c:ℤ) = 2 * (c:ℤ) * (d:ℤ) := by
      linear_combination hz
    have ge : 2 * (c:ℤ) * (d:ℤ) ≤ ((c:ℤ))^2 + ((d:ℤ))^2 := by
      nlinarith [sq_nonneg ((c:ℤ) - (d:ℤ))]
    have hc0 : (0:ℤ) ≤ (c:ℤ) := Nat.cast_nonneg c
    linarith

/-- 情形 B：a=2, b=3, c=2 无解。二次方程 d² + 37 = 8d ⟹ d ≤ 8
    （d ≥ 9 时 d² > 8d），素数 d ∈ {2,3,5,7}，逐一 norm_num 排除
    （有限可判定命题，范围在陈述中写明）。 -/
-- 层级：W2 条件性（显式素性前提 hd）。
theorem no_sol_232 (d : ℕ) (hd : Nat.Prime d) : ¬ SatisfiesQ 2 3 2 d := by
  intro h
  have hpos : 0 < 2 * 3 * d :=
    Nat.mul_pos (by norm_num : (0:ℕ) < 2 * 3)
      (Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hd.two_le)
  rw [satisfiesQ_iff_nat_add 2 3 2 d hpos] at h
  have hkey : d * d + 37 = 8 * d := by linear_combination h
  have hd8 : d ≤ 8 := by
    by_contra hcon
    have h9 : 9 ≤ d := by omega
    have hbig : 9 * d ≤ d * d := Nat.mul_le_mul_right d h9
    have hsmall : 8 * d < 9 * d := by omega
    linarith
  have h2 : 2 ≤ d := hd.two_le
  interval_cases d
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)

/-- 情形 C：a=2, b=3, c=3 无解。二次方程 d² + 46 = 11d ⟹ d ≤ 11
    （d ≥ 12 时 d² > 11d），素数 d ∈ {2,3,5,7,11}，逐一 norm_num 排除。 -/
-- 层级：W2 条件性（显式素性前提 hd）。
theorem no_sol_233 (d : ℕ) (hd : Nat.Prime d) : ¬ SatisfiesQ 2 3 3 d := by
  intro h
  have hpos : 0 < 2 * 3 * d :=
    Nat.mul_pos (by norm_num : (0:ℕ) < 2 * 3)
      (Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hd.two_le)
  rw [satisfiesQ_iff_nat_add 2 3 3 d hpos] at h
  have hkey : d * d + 46 = 11 * d := by linear_combination h
  have hd11 : d ≤ 11 := by
    by_contra hcon
    have h12 : 12 ≤ d := by omega
    have hbig : 11 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
    have hsmall : 11 * d < 12 * d := by omega
    linarith
  have h2 : 2 ≤ d := hd.two_le
  interval_cases d
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)

/-- 情形 D：a=2, b=3, c=5, d < 7 无解。素数 d ∈ {2,3,5}，
    逐一 norm_num 排除（d = 7 时成立——那正是原基底，见 sat_family_2_3_5_7）。 -/
-- 层级：W2 条件性（显式前提 hd（素性）与 hlt : d < 7）。
theorem no_sol_235_small (d : ℕ) (hd : Nat.Prime d) (hlt : d < 7) :
    ¬ SatisfiesQ 2 3 5 d := by
  intro h
  have h2 : 2 ≤ d := hd.two_le
  interval_cases d
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)
  · exact absurd h (by decide)
  · exact absurd hd (by decide)

/-! #### 主定理：素数解的字典序最小性（全局，无范围限制） -/

/-- **最小素数解定理（本轮核心）**：设 (a,b,c,d) 全部为素数且满足
    SatisfiesQ（即 e₁²−e₃ = p₁p₂p₄ 的 ℕ 层编码），则
    (a,b,c,d) = (2,3,5,7)，或它在字典序下严格大于 (2,3,5,7)。
    结合 sat_family_2_3_5_7（(2,3,5,7) 本身是解）：
    **(2,3,5,7) 是 42-关系在素数基底类中的字典序最小解**。
    证明方式：逐槽位排除（no_sol_22/232/233/235_small）+ 素数 ≥ 2 的
    槽位下界——全部是不等式/二次方程论证，无范围限制、无枚举伪装。
    证明什么：最小性（全局）。不证明什么：全素数解全局唯一
    （字典序更大处可能还有素数解，未排除）；选择原理本身。 -/
-- 层级：W2 条件性（显式前提 h : SatisfiesQ 与四槽位素性 ha–hd）。
theorem prime_solution_lex_min (a b c d : ℕ) (h : SatisfiesQ a b c d)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d) :
    (a, b, c, d) = (2, 3, 5, 7) ∨ 2 < a ∨ (a = 2 ∧ 3 < b) ∨
      (a = 2 ∧ b = 3 ∧ 5 < c) ∨ (a = 2 ∧ b = 3 ∧ c = 5 ∧ 7 < d) := by
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · have ha2 : a = 2 := by
      rcases Nat.lt_or_ge a 2 with hx | hx
      · exact absurd hx (Nat.not_lt.2 (ha.two_le))
      · omega
    subst ha2
    rcases Nat.lt_or_ge b 4 with hb4 | hb4
    · rcases Nat.lt_or_ge b 3 with hx | hx
      · have hb2 : b = 2 := by have := hb.two_le; omega
        subst hb2
        exact absurd h (no_sol_22 c d)
      · have hb3 : b = 3 := by omega
        subst hb3
        rcases Nat.lt_or_ge c 6 with hc6 | hc6
        · rcases Nat.lt_or_ge c 3 with hx | hx
          · have hc2 : c = 2 := by have := hc.two_le; omega
            subst hc2
            exact absurd h (no_sol_232 d hd)
          · rcases Nat.lt_or_ge c 4 with hx | hx
            · have hc3 : c = 3 := by omega
              subst hc3
              exact absurd h (no_sol_233 d hd)
            · rcases Nat.lt_or_ge c 5 with hx | hx
              · have hc4 : c = 4 := by omega
                subst hc4
                exact absurd hc (by decide)
              · have hc5 : c = 5 := by omega
                subst hc5
                rcases Nat.lt_or_ge d 8 with hx | hx
                · rcases Nat.lt_or_ge d 7 with hx2 | hx2
                  · exact absurd h (no_sol_235_small d hd hx2)
                  · have hd7 : d = 7 := by omega
                    subst hd7
                    exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · exact Or.inr (Or.inl ha3)

/-! #### 范围定理：[1,12]⁴ 内全素数解恰为 (2,3,5,7) 的六个排列 -/

/-- 全素数解过滤器（可计算）：solsUpTo 的输出中四槽位全素数者。 -/
def primeSolsUpTo (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (solsUpTo N).filter fun q =>
    Nat.Prime q.1 ∧ Nat.Prime q.2.1 ∧ Nat.Prime q.2.2.1 ∧ Nat.Prime q.2.2.2

/-- **范围定理（[1,12]⁴，decide 只用于该有限可判定命题）**：
    范围内全素数解**恰好**是 {2,3,5,7} 的六个排列（c 槽固定为 5，
    因 RHS = p₁p₂p₄ 排除 c 槽；六排列即 (p₁,p₂,p₄) 位上 {2,3,7} 的全排列）。
    与第四轮 solsUpTo_12_eq 的 36 解对照：其余 30 个解含合数或 1。
    证明什么：范围内的素数解分类。不证明什么：范围外无其他素数解
    （全局唯一性未证，见 prime_solution_lex_min 的 docstring）。 -/
-- 层级：W1 严格（来源：本文件 `solsUpTo`/`primeSolsUpTo` 定义与 [1,12]⁴ 有限枚举）。
theorem primeSolsUpTo_12_eq :
    primeSolsUpTo 12 =
      [(2, 3, 5, 7), (2, 7, 5, 3), (3, 2, 5, 7), (3, 7, 5, 2), (7, 2, 5, 3), (7, 3, 5, 2)] := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 4000000 in
  decide

/-! #### WeavingBase 衔接与打包定理 -/

/-- SatisfiesQ 与 WeavingBase 上 e₁²−e₃ = p₁p₂p₄ 的等价
    （基底正性下 ℕ 截断减法无损）。 -/
-- 层级：W1 严格（`B : WeavingBase` 为结构参数，正性前提由结构字段内部消解）。
theorem satisfiesQ_iff_weaving (B : CSQIT_W1.MinimalCost.WeavingBase) :
    CSQIT_W1.MinimalCost.WeavingBase.e1 B ^ 2 -
        CSQIT_W1.MinimalCost.WeavingBase.e3 B = B.p1 * B.p2 * B.p4 ↔
      SatisfiesQ B.p1 B.p2 B.p3 B.p4 := by
  have hpos : 0 < B.p1 * B.p2 * B.p4 :=
    Nat.mul_pos (Nat.mul_pos B.p1_pos B.p2_pos) B.p4_pos
  rw [satisfiesQ_iff_nat_add B.p1 B.p2 B.p3 B.p4 hpos]
  constructor
  · intro hEq
    simp only [CSQIT_W1.MinimalCost.WeavingBase.e1,
      CSQIT_W1.MinimalCost.WeavingBase.e3] at hEq
    omega
  · intro hEq
    simp only [CSQIT_W1.MinimalCost.WeavingBase.e1,
      CSQIT_W1.MinimalCost.WeavingBase.e3]
    omega

/-- **基元选择原理的形式化锚点（本轮主结论）**：
    MinimalCost.mkBase = (2,3,5,7) 是"满足 42-关系的最小素数基底"——
    任何满足 e₁²−e₃ = p₁p₂p₄ 的全素数 WeavingBase 在字典序下
    ≥ mkBase 的取值。这把第四轮"{2,3,5,7} 不是唯一解"升级为：
    {2,3,5,7} 在素数基底类中由**最小性**唯一刻画——
    宇宙基元 = 最小素数解，一个可检验的数学陈述。
    证明什么：最小性刻画（全局定理 + 范围内恰六排列）。
    不证明什么："宇宙必然取最小素数解"（选择原理是诠释/声明假设，
    进 DETERMINACY 假设清单）；全素数解全局唯一性；基底选择的
    物理必然性（那是 W3 层）。 -/
theorem mkBase_is_min_prime_solution :
    SatisfiesQ 2 3 5 7 ∧
      (∀ a b c d : ℕ, SatisfiesQ a b c d → Nat.Prime a → Nat.Prime b →
        Nat.Prime c → Nat.Prime d →
        (a, b, c, d) = (2, 3, 5, 7) ∨ 2 < a ∨ (a = 2 ∧ 3 < b) ∨
          (a = 2 ∧ b = 3 ∧ 5 < c) ∨ (a = 2 ∧ b = 3 ∧ c = 5 ∧ 7 < d)) :=
  ⟨sat_family_2_3_5_7, fun a b c d h ha hb hc hd =>
    prime_solution_lex_min a b c d h ha hb hc hd⟩

/-! ============================================================================
   第六轮：宇宙层级性——不可无限分解与层级决定性（2026-11-05）

   命题（用户理论的三层结构）：
   (1) 宇宙有基础层级，且**不可无限分解**——分解链必终止于原子层；
   (2) 基础层级的规律固定、基本——原子 = 素数，算术基本定理保证
       原子层的唯一刻画（分解结果不依赖分解路径）；
   (3) 越往上累积越体现集合整体性：个体依旧遵循基本律（第五轮
       satisfiesQ_iff_weaving：编织恒等式 ↔ 基本律），上层量由下层量
       唯一决定（组成性），而基本公理**不直接决定**全集层的取值
       （第三轮 no_determiner 机制）——"集合们的规律是另一层的规律"。

   形式化什么（真证明，全部无范围限制）：
   · no_infinite_decomposition：无穷真因子分解链不存在——ℕ 分解结构
     良基，链长 ≤ f 0 − 1；
   · exists_prime_factor_ge2：每个 ≥ 2 的数都有素因子（原子层可达）；
   · prime_factorization_unique：素分解在置换意义下唯一（FTA；
     Mathlib Nat.primeFactorsList_unique 的显式重述）——原子层固定；
   · prime_lt_7：7 之下的素数恰为 2,3,5（基础层"最小原子"局部刻画）；
   · mkBase_slots_are_atoms：理论基底 (2,3,5,7) 的四槽位全是原子；
   · tower_determined_by_individuals：层级塔 个体 → 群阶 → closure_N
     的组成性（个体相同则各层全同）；
   · closure_tower_accumulates：理论历史中的层间严格递增 8 < 64 < 420 < 840
     （向上累积的具体实例，复用 Foundation 既有定理）；
   · hierarchy_picture：打包定理。

   不证明什么（如实登记）：
   · "物理宇宙不可无限分解"——本文件证明的是形式模型（ℕ 分解结构）
     内的良基性；模型 → 物理宇宙的映射是诠释假设（DETERMINACY 假设 7）；
   · "每层适用规律不同 / 基本律影响递减"的**定量**意义——此处只形式化
     定性分离：组成性（上层 = 下层量的函数）+ 分离性（全集层值不被
     基本公理直接决定）。"影响度量随层级递减"未定义、未证；
   · 基础规律"最高级"——诠释层语词，不形式化。 -/

/-! #### 层 0：不可无限分解（ℕ 分解结构的良基性） -/

/-- **不可无限分解定理（全局）**：无穷真因子分解链不存在。
    设 f 0 ≥ 2，且每步 f(i+1) 整除 f(i)、≥ 2 且严格更小
    （"分解"的形式化：每个复合体给出更小的非平凡因子）。则矛盾：
    归纳证 f i + i ≤ f 0（严格递减每步至少让链值 −1），
    取 i = f 0 得 f (f 0) ≤ 0，与 f (f 0) ≥ 2 矛盾。
    证明什么：形式模型内向下分解必终止（不可无限分解）。
    不证明什么：物理宇宙的有限可分解性（诠释映射，见节头）。 -/
-- 层级：W2 条件性（显式前提 hn 与逐步分解条件 hstep）。
theorem no_infinite_decomposition (f : ℕ → ℕ) (hn : 2 ≤ f 0)
    (hstep : ∀ i, f (i + 1) ∣ f i ∧ 2 ≤ f (i + 1) ∧ f (i + 1) < f i) : False := by
  have key : ∀ i, f i + i ≤ f 0 := by
    intro i
    induction i with
    | zero => omega
    | succ k ih =>
      have h1 := hstep k
      omega
  have hlast := key (f 0 + 1)
  have h2last : 2 ≤ f (f 0 + 1) := (hstep (f 0)).2.1
  omega

/-- **原子可达性**：每个 ≥ 2 的数都有素因子 p（p ∣ n 且 p ≤ n）——
    分解链向下必达素原子（与 no_infinite_decomposition 合读：
    链终止处恰是不可再分的原子层）。 -/
-- 层级：W2 条件性（显式前提 hn : 2 ≤ n）。
theorem exists_prime_factor_ge2 (n : ℕ) (hn : 2 ≤ n) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hlist : n.primeFactorsList ≠ [] :=
    (Nat.primeFactorsList_ne_nil n).2 (by omega)
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil n.primeFactorsList hlist
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp,
    Nat.dvd_of_mem_primeFactorsList hp, Nat.le_of_mem_primeFactorsList hp⟩

/-- **原子层规律固定（算术基本定理）**：任何素数分解在置换意义下唯一——
    分解结果不依赖分解路径。原子层不是任意选的：它被唯一刻画。
    （Mathlib Nat.primeFactorsList_unique 的显式重述。） -/
-- 层级：W2 条件性（显式前提 hn、h₁、h₂；结论为 Mathlib 唯一性定理的重述）。
theorem prime_factorization_unique (n : ℕ) (hn : n ≠ 0) (l : List ℕ)
    (h₁ : List.prod l = n) (h₂ : ∀ p ∈ l, Nat.Prime p) :
    List.Perm l n.primeFactorsList :=
  Nat.primeFactorsList_unique h₁ h₂

/-! #### 层 0 的固定性：理论基底落在原子层上 -/

/-- **基础层的局部刻画**：小于 7 的素数只有 2、3、5——
    (2,3,5,7) 的前三个槽位正是"7 之下的全部原子"。 -/
-- 层级：W2 条件性（显式素性与上界前提 hp、hlt）。
theorem prime_lt_7 (p : ℕ) (hp : Nat.Prime p) (hlt : p < 7) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hp (by decide)

/-- **基础层的原子身份**：理论基底 (2,3,5,7) 的四个槽位全部是 ℕ 的
    原子（素数）——CSQIT 的基础层级就落在分解结构的原子层上，
    结合第五轮 prime_solution_lex_min：且是素数基底类的最小取值。 -/
-- 层级：W1 严格（来源：`Nat.Prime` 的可判定实例）。
theorem mkBase_slots_are_atoms :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 := by
  decide

/-! #### 层级组成性：上层量 = 下层量的函数（集合整体性） -/

/-- **层级组成性（集合整体性）**：层级塔
      个体层 (p₁,p₂,p₃,p₄) → 集合层 (e₁..e₄, A₄/A₅/PSL 群阶)
      → 全集层 closure_N = lcm(A₄,A₅,PSL)/2
    的每一层量都是下层量的函数：个体分量相同 ⇒ 所有层量相同。
    这把"越往上累积越体现集合整体性"形式化为**决定性**：
    上层取值完全由下层取值决定；同时个体层的基本律仍被每个个体满足
    （satisfiesQ_iff_weaving，第五轮）——"集合内的个体依旧遵循基本规律"。 -/
-- 层级：W2 条件性（显式个体相等前提 h1–h4；另含 W1 定义展开部分）。
theorem tower_determined_by_individuals
    (B B' : CSQIT_W1.MinimalCost.WeavingBase)
    (h1 : B.p1 = B'.p1) (h2 : B.p2 = B'.p2) (h3 : B.p3 = B'.p3) (h4 : B.p4 = B'.p4) :
    CSQIT_W1.MinimalCost.WeavingBase.e1 B = CSQIT_W1.MinimalCost.WeavingBase.e1 B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.e2 B = CSQIT_W1.MinimalCost.WeavingBase.e2 B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.e3 B = CSQIT_W1.MinimalCost.WeavingBase.e3 B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.e4 B = CSQIT_W1.MinimalCost.WeavingBase.e4 B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.A4_order_B B =
      CSQIT_W1.MinimalCost.WeavingBase.A4_order_B B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.A5_order_B B =
      CSQIT_W1.MinimalCost.WeavingBase.A5_order_B B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.PSL27_order_B B =
      CSQIT_W1.MinimalCost.WeavingBase.PSL27_order_B B' ∧
    CSQIT_W1.MinimalCost.WeavingBase.closure_N B =
      CSQIT_W1.MinimalCost.WeavingBase.closure_N B' := by
  cases B with
  | mk a1 a2 a3 a4 _ _ _ _ =>
    subst h1
    subst h2
    subst h3
    subst h4
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **向上累积（具体实例）**：理论历史中的层级塔严格递增——
    closure_sequence_extended 0 = 8（= p₁³，W1 注释级链接）<
    closure_sequence_extended 1 = 64 < totalClosure = 420 <
    closure_sequence_extended 3 = 840。层间数值关系复用 Foundation
    既有定理（closure_sequence_extended_values、totalClosure_eq_420）。 -/
theorem closure_tower_accumulates :
    8 < CSQIT_W1.Foundation.closure_sequence_extended 1 ∧
    CSQIT_W1.Foundation.closure_sequence_extended 1 <
      CSQIT_W1.Foundation.totalClosure ∧
    CSQIT_W1.Foundation.totalClosure <
      CSQIT_W1.Foundation.closure_sequence_extended 3 := by
  have h1 : CSQIT_W1.Foundation.closure_sequence_extended 1 = 64 :=
    CSQIT_W1.Foundation.closure_sequence_extended_values.2.1
  have h3 : CSQIT_W1.Foundation.closure_sequence_extended 3 = 840 :=
    CSQIT_W1.Foundation.closure_sequence_extended_values.2.2.2.1
  rw [h1, h3, CSQIT_W1.Foundation.totalClosure_eq_420]
  norm_num

/-! #### 层级分离：集合层的规律是另一层的规律 -/

/-- **层级图景（打包定理）**：三条分层证据合一——
    (1) 不可无限分解：无穷真因子分解链不存在（no_infinite_decomposition）；
    (2) 原子层固定：素分解在置换意义下唯一（FTA）；
    (3) 分离性：基本公理（CompilerAxiom 五字段）**不直接决定**全集层
        闭包值（复用第三轮 closure_not_determined_by_fields）——
        集合层量由集合层规则（lcm/2）作用于个体值而得
        （tower_determined_by_individuals 的组成性），
        不是基本公理的推论。"集合们的规律是另一层的规律"。 -/
-- 层级：W3 层诠释（宇宙层级图景的诠释性打包；另含 W1/W2 部分）。
theorem hierarchy_picture :
    (∀ f : ℕ → ℕ, 2 ≤ f 0 →
        (∀ i, f (i + 1) ∣ f i ∧ 2 ≤ f (i + 1) ∧ f (i + 1) < f i) → False) ∧
    (∀ n : ℕ, n ≠ 0 → ∀ l : List ℕ, List.prod l = n →
        (∀ p ∈ l, Nat.Prime p) → List.Perm l n.primeFactorsList) ∧
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ p : ℕ × ℕ × ℕ, f (closureModel p).1 = (closureModel p).2 :=
  ⟨no_infinite_decomposition,
    fun n hn l h₁ h₂ => Nat.primeFactorsList_unique h₁ h₂,
    closure_not_determined_by_fields⟩

end IndependenceCheck
