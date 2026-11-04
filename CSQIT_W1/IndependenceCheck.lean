import CSQIT_W1.CompilerAxioms
import CSQIT_W1.MinimalCost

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
theorem no_determiner {V P : Type} (model : P → FieldValueModel V)
    (h_fields : ∀ p q : P, (model p).1 = (model q).1)
    (p₁ p₂ : P) (h_values : (model p₁).2 ≠ (model p₂).2) :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → V, ∀ p : P, f (model p).1 = (model p).2 := by
  rintro ⟨f, hf⟩
  have e₁ := hf p₁
  have e₂ := hf p₂
  exact h_values (by rw [← e₁, ← e₂, h_fields p₁ p₂])

/-! #### 应用 1：闭包值 420（群阶 12/60/168 + lcm/2 规则） -/

theorem paramClosure_12_60_168_ne_13_60_168 :
    paramClosure 12 60 168 ≠ paramClosure 13 60 168 := by
  rw [paramClosure_matches_totalClosure, paramClosure_13_60_168_eq_5460]
  decide

/-- 闭包模型族：参数 (g4, g5, g7)，五字段恒为 instNatAdd。 -/
def closureModel (p : ℕ × ℕ × ℕ) : FieldValueModel ℕ :=
  ⟨instNatAdd, paramClosure p.1 p.2.1 p.2.2⟩

/-- **主定理 A1（12/60/168 → 420）**：闭包值不是五字段的任何函数。
    同时核实的字段事实：族内所有模型五字段逐字相同（rfl 可见）。 -/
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
theorem order12_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ g : ℕ, f (orderModel4 g).1 = (orderModel4 g).2 :=
  no_determiner orderModel4 (fun _ _ => rfl) 12 13 (by
    show paramClosure 12 60 168 ≠ paramClosure 13 60 168
    exact paramClosure_12_60_168_ne_13_60_168)

/-- **主定理 A3（群阶 60）**：A5_order = 60 不是五字段的任何函数。
    换参 (12,61,168)：lcm(lcm(12,61),168)/2 = 10248/2 = 5124 ≠ 420。 -/
theorem order60_not_determined_by_fields :
    ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ,
      ∀ g : ℕ, f (orderModel5 g).1 = (orderModel5 g).2 :=
  no_determiner orderModel5 (fun _ _ => rfl) 60 61 (by
    show paramClosure 12 60 168 ≠ paramClosure 12 61 168
    decide)

/-- **主定理 A4（群阶 168）**：PSL27_order = 168 不是五字段的任何函数。
    换参 (12,60,169)：lcm(60,169)/2 = 10140/2 = 5070 ≠ 420。 -/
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
theorem forty_two_unique_of_base (B : WeavingBase)
    (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) :
    (e1 B) ^ 2 - e3 B = 42 := by
  simp only [e1, e3, h₁, h₂, h₃, h₄]
  norm_num

/-- **Forced（105）**：给定基底，p₂·p₃·p₄ = 105 唯一确定。
    既有值定理：ObserverLayering.alpha_level_n_eq_105（mkBase 处）。 -/
theorem one_o_five_unique_of_base (B : WeavingBase)
    (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) :
    B.p2 * B.p3 * B.p4 = 105 := by
  simp only [h₂, h₃, h₄]

/-- **Forced（289）**：给定基底，e₁² = 289 唯一确定（e₁ = 17）。
    既有值定理：Foundation.darkEnergyNum_eq_289。 -/
theorem two_eighty_nine_unique_of_base (B : WeavingBase)
    (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) :
    (e1 B) ^ 2 = 289 := by
  simp only [e1, h₁, h₂, h₃, h₄]
  norm_num

/-- **Forced（8）**：给定基底，p₁³ = 8 唯一确定。
    对应 Foundation.closure_sequence_extended 0 = 8 的结构来源
    （该链接为 MinimalCost §4 注释级，非形式化）。 -/
theorem eight_unique_of_base (B : WeavingBase) (h₁ : B.p1 = 2) :
    B.p1 ^ 3 = 8 := by
  simp only [h₁]
  norm_num

/-- **Forced（840）**：给定群阶 (12,60,168)，lcm = 840 唯一确定，
    且 840 = 2 · totalClosure（即 totalClosure = lcm/2 的中间步）。 -/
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
theorem hubbleModel_30_eq_hubbleConstant :
    (hubbleModel 30).2 = CSQIT_W1.Foundation.hubbleConstant := rfl

/-- **External 档定理（H₀）**：30 槽位不存在五字段决定函数——
    30→31 值变而公理照常成立。30/61 是框架外输入。 -/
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

end IndependenceCheck
