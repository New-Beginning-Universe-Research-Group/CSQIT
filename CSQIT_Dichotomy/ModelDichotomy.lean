/- ================================================================================
CSQIT — 模型二分：有限/无限模型分界（P-09 第二道关口的形式化面）
文件: CSQIT_Dichotomy/ModelDichotomy.lean
日期: 2026-12-25

================================================================================
定位与动机
================================================================================

P-09 账本备注反复出现「两道关口」：其一（温度↔因果熵架桥）的地基已由
EntropyEnergy.lean 第二阶段加厚；其二（有限/无限模型分界）此前只有散落的
单向结果——EntropyEnergy.lean 已证「无极小元 ⇒ 熵与能量处处 ≥ 1」（无限侧），
ScaleEntropy.lean 已证「熵零 ⟺ 极小元」，但两侧从未合拢成一个分界定理。

本文件补上这块（全部 W1，纯序结构 + ℕ + Classical.choice，零物理假设）：

  1. `no_minimal_descent`：无极小元 ⇒ 存在无穷严格下降链
     （从任一事件出发可无限向下追溯——「回放没有尽头」的序结构面）。
  2. **模型二分** `model_dichotomy`：任何非空因果序模型，要么有基底层，
     要么无极小元且存在无穷严格下降链——二者必居其一，不可兼得。
  3. 有限侧：非空有限模型必有基底层（`finite_model_has_base`），
     绝对零度（熵零、零能）在某处可达（`finite_model_zero_entropy` /
     `finite_model_zero_energy`）；有限模型不可能无极小元
     （`finite_no_minimal_false`）。
  4. 无限侧见证：ℤ 的线性序无极小元、可无限下降（`int_model_no_minimal` /
     `int_model_descent`）——无基底不是逻辑怪胎，是现实序结构的命运之一。
  5. `descent_not_finitely_covered`：无穷下降链不能被任何有限清单覆盖
     ——接 ReplayEvent「有限清单装不下回放」：无基底模型的回放没有尽头。

诚实边界：本文件只处理序结构；「物理宇宙的因果序属于哪一侧」是经验问题，
形式化不裁决。P-09 两道关口本身（温度↔因果熵的物理架桥、现实模型归属）
仍未过，状态维持候选。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy
import CSQIT_EntropyEnergy.EntropyEnergy

namespace CSQIT.Dichotomy

open CSQIT.ScaleEntropy CSQIT.EntropyEnergy

/-! ## 1. 无限侧：无穷下降链 -/

/-- **无极小元则有无穷严格下降链（W1）**：若每个事件都有严格因果前驱，
    则从任一事件 `x₀` 出发存在无穷严格下降链 `f`：
    `f 0 = x₀` 且 `f (n+1) < f n` 对一切 `n` 成立。

    证明用 Classical.choice 选取前驱函数后按自然数递归。 -/
theorem no_minimal_descent {M : Type*} [Preorder M] (x₀ : M)
    (hno : ∀ y : M, ∃ z : M, z < y) :
    ∃ f : ℕ → M, f 0 = x₀ ∧ ∀ n : ℕ, f (n+1) < f n := by
  classical
  choose next hnext using hno
  refine ⟨fun n => Nat.rec x₀ (fun _ acc => next acc) n, rfl, fun n => ?_⟩
  exact hnext (Nat.rec x₀ (fun _ acc => next acc) n)

/-- 下降链的传递严格下降（W1）：`m < n` 则 `f n < f m`。 -/
theorem descent_lt {M : Type*} [Preorder M] {f : ℕ → M}
    (hf : ∀ n : ℕ, f (n+1) < f n) :
    ∀ m n : ℕ, m < n → f n < f m := by
  intro m n h
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact lt_trans (hf n) (ih h')
    · subst h'; exact hf _

/-- **有限清单装不下无穷下降（W1）**：任何有限集 `S` 都漏掉下降链的某一项。

    接 ReplayEvent 的回放界：无基底模型的回放没有尽头——任何有限清单
    都只是无穷因果链的一个有限截面。 -/
theorem descent_not_finitely_covered {M : Type*} [Preorder M]
    {f : ℕ → M} (hf : ∀ n : ℕ, f (n+1) < f n) (S : Finset M) :
    ∃ n : ℕ, f n ∉ S := by
  classical
  by_contra hall
  push_neg at hall
  have hinj : Function.Injective f := by
    intro a b hab
    rcases lt_or_ge a b with h | h
    · exact absurd hab (Ne.symm (ne_of_lt (descent_lt hf a b h)))
    · rcases eq_or_lt_of_le h with h' | h'
      · exact h'.symm
      · exact absurd hab (ne_of_lt (descent_lt hf b a h'))
  set t : Finset M := Finset.univ.image (fun i : Fin (S.card + 1) => f i) with ht
  have hsub : t ⊆ S := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hall i
  have hcard : t.card = S.card + 1 := by
    rw [ht, Finset.card_image_of_injective _
      (fun a b hab => Fin.val_injective (hinj hab)), Finset.card_fin]
  have hle : t.card ≤ S.card := Finset.card_le_card hsub
  omega

/-! ## 2. 模型二分 -/

/-- **模型二分（W1，P-09 第二道关口的形式化面）**：任何非空因果序模型，
    要么有基底层（存在不被任何事件因果先于的事件），要么无极小元
    且存在无穷严格下降链——二者必居其一。

    物理诠释（W3）：有限侧 = 层级塔有底，绝对零度有终点；
    无限侧 = 回放没有尽头，零度处处不可达。归属是经验问题，形式化不裁决。 -/
theorem model_dichotomy {M : Type*} [Preorder M] (x₀ : M) :
    (∃ b : M, ∀ y : M, ¬ y < b) ∨
    ((∀ y : M, ∃ z : M, z < y) ∧ ∃ f : ℕ → M, f 0 = x₀ ∧ ∀ n : ℕ, f (n+1) < f n) := by
  by_cases h : ∃ b : M, ∀ y : M, ¬ y < b
  · exact Or.inl h
  · right
    have hno : ∀ y : M, ∃ z : M, z < y := fun y =>
      Classical.byContradiction fun hn => h ⟨y, fun z hz => hn ⟨z, hz⟩⟩
    exact ⟨hno, no_minimal_descent x₀ hno⟩

/-! ## 3. 有限侧：基底存在与绝对零度可达 -/

variable {M : Type*} [Preorder M] [Fintype M]

/-- **有限模型必有基底层（W1）**：非空有限因果序模型中，因果熵在某处
    取最小值，该处即为极小元（若有更前者，熵严格更小，矛盾）。 -/
theorem finite_model_has_base [Nonempty M] : ∃ b : M, ∀ y : M, ¬ y < b := by
  classical
  obtain ⟨x0⟩ : Nonempty M := inferInstance
  have hex : ∃ k : ℕ, ∃ x : M, causalEntropy x = k := ⟨_, x0, rfl⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  refine ⟨b, fun y hy => ?_⟩
  have hlt : causalEntropy y < causalEntropy b := causalEntropy_strictMono hy
  rw [hb] at hlt
  have hle : Nat.find hex ≤ causalEntropy y :=
    Nat.find_le (⟨y, rfl⟩ : ∃ x : M, causalEntropy x = causalEntropy y)
  omega

/-- **有限模型绝对零度可达（W1）**：非空有限模型中，因果熵为零在某处实现
    ——基底层存在且熵零可达。 -/
theorem finite_model_zero_entropy [Nonempty M] : ∃ x : M, causalEntropy x = 0 := by
  obtain ⟨b, hb⟩ := finite_model_has_base (M := M)
  exact ⟨b, causalEntropy_zero_iff_minimal.mpr hb⟩

/-- **有限模型零能可达（W1）**：能量版——换算零点固定，基底层能量为零。 -/
theorem finite_model_zero_energy (r : Rescale) [Nonempty M] :
    ∃ x : M, energy r x = 0 := by
  obtain ⟨b, hb⟩ := finite_model_has_base (M := M)
  exact ⟨b, (energy_zero_iff_minimal r).mpr hb⟩

/-- **有限模型不可能无极小元（W1）**：有限侧与无限侧互斥的精确形式——
    非空有限模型中「每个事件都有因果前驱」直接矛盾。 -/
theorem finite_no_minimal_false [Nonempty M]
    (hno : ∀ y : M, ∃ z : M, z < y) : False := by
  obtain ⟨b, hb⟩ := finite_model_has_base (M := M)
  obtain ⟨z, hz⟩ := hno b
  exact hb z hz

/-! ## 4. 无限侧见证：ℤ 模型 -/

/-- **无限模型见证（W1）**：ℤ 的线性序无极小元——无基底不是逻辑怪胎，
    是现实序结构的命运之一。 -/
theorem int_model_no_minimal : ∀ x : ℤ, ∃ y : ℤ, y < x :=
  fun x => ⟨x - 1, by omega⟩

/-- ℤ 模型中的无穷下降链（W1）：`f n = -n` 严格下降，永无尽头。 -/
theorem int_model_descent : ∃ f : ℕ → ℤ, f 0 = 0 ∧ ∀ n : ℕ, f (n+1) < f n :=
  no_minimal_descent 0 int_model_no_minimal

end CSQIT.Dichotomy
