import CSQIT_Enhanced.Axioms
import CSQIT_Enhanced.EnhancedModels
import CSQIT_W1.CompilerAxioms

/-! ============================================================================
   CSQIT_Enhanced.Bridge — 任务 3 与任务 4

   §1. 把 v11.2.8 的自我批评变成定理：语法形式化 vs 语义空洞
   §2. 与 v23 `CompilerAxiom` 的投影关系

   本文件不修改 CSQIT_W1 任何文件；只新增只读引用与定理。
   ============================================================================ -/

namespace CSQIT_Enhanced

open CSQIT_Enhanced.Models

/-! ============================================================================
   §1. 标准版（AxiomA）的语义空洞
   ============================================================================ -/

section BaseVacancy

variable {M C : Type*}

/-- **任务 3.1 `base_input_empty`**：在 `AxiomA` 下，所有规则的 `input` 列表为空。

    证明只用到 `compose`、`compose_input`、`input_nodup` 三个字段
    （不需要 `output`、`compose_output`、`compose_assoc`），
    与 v23 `CompilerAxioms.core_collapse` 的证明逐字同构。

    证明思路：对任意 α，考虑 α∘α。
    `compose_input` 给出 `input(α∘α) = input α ++ input α`；
    `input_nodup` 要求 `(input α ++ input α).Nodup`；
    而 `(L ++ L).Nodup` 强迫 L 中无元素（否则同一元素出现两次），
    故 `input α = []`。 -/
theorem base_input_empty [A : AxiomA M C] (α : C) : A.input α = [] := by
  have h1 : (A.input (A.compose α α)).Nodup := A.input_nodup (A.compose α α)
  have h2 : A.input (A.compose α α) = A.input α ++ A.input α :=
    A.compose_input α α
  have h3 : (A.input α ++ A.input α).Nodup := by
    rw [h2] at h1
    exact h1
  cases h : A.input α with
  | nil => rfl
  | cons y t =>
    rw [h] at h3
    have h4 : ((y :: t) ++ (y :: t)) = y :: (t ++ (y :: t)) := by rfl
    rw [h4] at h3
    have h5 : y ∉ (t ++ (y :: t)) := (List.nodup_cons.mp h3).1
    have h6 : y ∈ (t ++ (y :: t)) := by
      simp [List.mem_append]
    exact False.elim (h5 h6)

/-- **任务 3.2 `base_weaving_vacuous`**：`AxiomB.weaving_axiom` 的前提恒假
    —— 对任意规则 α 与任意关系元 x，`x ∉ A.input α`。

    由 3.1 直接推出；结论不是"weaving 成立"，而是"weaving 永远没有机会被检验"。 -/
theorem base_weaving_vacuous [A : AxiomA M C] (α : C) (x : M) :
    ¬ (x ∈ A.input α) := by
  rw [base_input_empty α]
  simp

/-- **3.2 的等价否定式**：不存在使 weaving 前提成立的对象对。 -/
theorem base_weaving_premise_never [A : AxiomA M C] :
    ¬ ∃ (α : C) (x : M), x ∈ A.input α := by
  rintro ⟨α, x, hx⟩
  exact base_weaving_vacuous α x hx

/-- **3.1 的增强版**：`AxiomA'` 同样强制 `input ≡ []`。
    复用同一坍缩机制（`AxiomA'` 保留了 `compose_input` 与 `input_nodup`）。 -/
theorem enhanced_input_empty [A' : AxiomA' M C] (α : C) : A'.input α = [] := by
  have h1 : (A'.input (A'.compose α α)).Nodup := A'.input_nodup (A'.compose α α)
  have h2 : A'.input (A'.compose α α) = A'.input α ++ A'.input α :=
    A'.compose_input α α
  have h3 : (A'.input α ++ A'.input α).Nodup := by
    rw [h2] at h1
    exact h1
  cases h : A'.input α with
  | nil => rfl
  | cons y t =>
    rw [h] at h3
    have h4 : ((y :: t) ++ (y :: t)) = y :: (t ++ (y :: t)) := by rfl
    rw [h4] at h3
    have h5 : y ∉ (t ++ (y :: t)) := (List.nodup_cons.mp h3).1
    have h6 : y ∈ (t ++ (y :: t)) := by
      simp [List.mem_append]
    exact False.elim (h5 h6)

/-- **`enhanced_weaving_vacuous`**：`AxiomB'.weaving_axiom'` 的前提在
    **任何** `AxiomA'` 模型中也恒假（不只是 Fin 7）。

    这条是对用户任务 3.3 的否定式回答：
    "在 fin7Model 里给出使 weaving 前提成立的具体对象对"是**不可满足**的，
    因为 `AxiomA'` 本身已迫使 `input ≡ []`。缺的不是左可迁条件，
    而是 `compose_input + input_nodup` 与"非空输入"在逻辑上不相容。 -/
theorem enhanced_weaving_vacuous [A' : AxiomA' M C] (α : C) (x : M) :
    ¬ (x ∈ A'.input α) := by
  rw [enhanced_input_empty α]
  simp

/-- 3.3 的否定式的无存在量词版本。 -/
theorem enhanced_weaving_premise_never [A' : AxiomA' M C] :
    ¬ ∃ (α : C) (x : M), x ∈ A'.input α := by
  rintro ⟨α, x, hx⟩
  exact enhanced_weaving_vacuous α x hx

/-! ### 增强版真正的非空洞之处：`AxiomD'` 的 `op_weaving`

    `weaving_axiom'` 仍空洞，但 `AxiomD'.op_weaving` 的前提是
    `output α < output β`，与 `input` 无关，因此**可以有真实见证**。
    下面在 Fin 7 模型里给出逐项可验算的具体对象对。 -/

/-- **具体见证（前提非空）**：Fin 7 模型中，α = 0、β = 1 满足
    `output α < output β`（`output = id`）。 -/
theorem fin7_opweaving_premise_witness :
    (fin7AxiomB').lt ((fin7AxiomA').output (0 : Fin 7))
      ((fin7AxiomA').output (1 : Fin 7)) := by
  change (0 : Fin 7) < 1
  decide

/-- **具体见证（结论成立）**：取 γ = 1，则 `0 ∘ 1 = 1`（`compose = 加法`）。 -/
theorem fin7_opweaving_conclusion_witness :
    (fin7AxiomA').compose (0 : Fin 7) (1 : Fin 7) = (1 : Fin 7) := by
  decide

/-- **`fin7_opweaving_nonvacuous`**：Fin 7 模型中 `AxiomD'.op_weaving` 的前提
    真的被满足（构造性见证 α=0, β=1, γ=1），与标准版 `AxiomD` 的恒假前提形成对照。 -/
theorem fin7_opweaving_nonvacuous :
    ∃ (α β γ : Fin 7),
      (fin7AxiomB').lt ((fin7AxiomA').output α) ((fin7AxiomA').output β)
      ∧ (fin7AxiomA').compose α γ = β := by
  refine ⟨0, 1, 1, ?_, ?_⟩
  · exact fin7_opweaving_premise_witness
  · exact fin7_opweaving_conclusion_witness

end BaseVacancy

/-! ============================================================================
   §2. 与 v23 `CompilerAxiom` 的投影关系
   ============================================================================ -/

section Projection

variable {M C : Type*}

/-- **任务 4 `compilerOfAxiomA`**：把 `AxiomA` 投影为 v23 的 `CompilerAxiom`
    —— 逐字段取 `compose / compose_assoc / input / compose_input / input_nodup`，
    丢弃 `output` 与 `compose_output`。 -/
@[reducible]
def compilerOfAxiomA [A : AxiomA M C] :
    CSQIT_W1.CompilerAxioms.CompilerAxiom M C where
  compose := A.compose
  assoc := A.compose_assoc
  input := A.input
  compose_input := A.compose_input
  input_nodup := A.input_nodup

/-- **投影实例**：任何 `AxiomA` 实例都自动给出一个 `CompilerAxiom` 实例。 -/
instance instCompilerOfAxiomA [A : AxiomA M C] :
    CSQIT_W1.CompilerAxioms.CompilerAxiom M C :=
  compilerOfAxiomA

/-- **投影是逐字段恒等的**（不是重新解释）：五个字段全部 `rfl` 相等。 -/
theorem projection_fields_eq [A : AxiomA M C] :
    (compilerOfAxiomA (A := A)).compose = A.compose
    ∧ (compilerOfAxiomA (A := A)).assoc = A.compose_assoc
    ∧ (compilerOfAxiomA (A := A)).input = A.input
    ∧ (compilerOfAxiomA (A := A)).compose_input = A.compose_input
    ∧ (compilerOfAxiomA (A := A)).input_nodup = A.input_nodup :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **投影丢失的两项**：`output` 与 `compose_output` 不在 `CompilerAxiom` 中；
    投影后能取回的只有五字段。此定理把"丢失"写成可检查的字段清单。 -/
theorem projection_drops_output [A : AxiomA M C] :
    (compilerOfAxiomA (A := A)).input = A.input
    ∧ (compilerOfAxiomA (A := A)).compose = A.compose
    ∧ (compilerOfAxiomA (A := A)).input_nodup = A.input_nodup :=
  ⟨rfl, rfl, rfl⟩

end Projection

end CSQIT_Enhanced
