import CSQIT_W1.AlgebraicTimeCircle

/-! ============================================================================
CSQIT v23.0.0 严格化 — 第八轮任务 1：curvature_energy 命题的证否
文件: CSQIT_W1/CurvatureEnergyRefutation.lean
日期: 2026-11-05

目的：
  GenerationBridge.lean 中的 `curvature_energy_strict_decreasing` 声称
  curvature_energy 在全部 n 上严格递减，且带唯一真 sorry。本文件给出
  **具体反例并形式化证否**，而不是缝补证明。

判定（见 BOUNDARIES §8）：
  命题 P := "curvature_energy 对 n 严格递减" 为 **假**。
  反例：n = 1 与 n = 8（1 < 8），但
     f(1) = C·8^(-3/4) < C = f(8)，
  即 f 在 [1,8] 段是**递增**的（f(8) 是峰值，见
  GB.curvature_energy_at_8_eq_prefactor 的 docstring 自述）；
  严格递减只在 n ≥ 8 成立，不是全 ℕ。

说明：GB 原陈述写作
  `StrictAnti (fun n => curvature_energy n (by omega))`
该 lambda 在 n = 0 处无法通过类型检查（缺 0 < n 前提），本身也说明
该命题未经形式化审视。本文件证否其可类型化的最强形式
（对全部 a < b 且 a,b > 0 的严格反单调）。

不新增 axiom、无 sorry；不改动任何现有定义与定理。
-/

namespace CSQIT_W1.CurvatureEnergyRefutation

open CSQIT_W1.Foundation
open CSQIT.V12.AlgebraicTimeCircle

/-- 把 hn 显式化的 curvature_energy 别名（便于陈述反例）。 -/
noncomputable def ce (n : ℕ) (hn : 0 < n) : ℝ := curvature_energy n hn

/-- n = 8 处的值：峰值 C = weavingStiffnessBase · inverseAlpha。 -/
-- 层级：W1 严格（由 curvature_energy 定义在 n = 8 处展开计算）。
theorem ce_eight : ce 8 (by norm_num) = weavingStiffnessBase * inverseAlpha := by
  unfold ce curvature_energy
  norm_num

/-- n = 1 处的值：C · 8^(¼·log₂(1/8))。 -/
-- 层级：W1 严格（由 curvature_energy 定义在 n = 1 处展开计算）。
theorem ce_one :
    ce 1 (by norm_num) =
      weavingStiffnessBase * inverseAlpha *
        ((8 : ℝ) ^ ((1 : ℝ) / 4 * log2 ((1 : ℝ) / 8))) := by
  unfold ce curvature_energy
  norm_num

/-- 关键数值事实：8^(¼·log₂(1/8)) = 8^(-3/4) < 1。 -/
-- 层级：W1 严格（纯实数 rpow 与 log 的数值不等式）。
theorem rpow_eighth_lt_one :
    ((8 : ℝ) ^ ((1 : ℝ) / 4 * log2 ((1 : ℝ) / 8))) < 1 := by
  -- log₂(1/8) = -3 < 0
  have hlog : log2 ((1 : ℝ) / 8) < 0 := by
    unfold CSQIT_W1.Foundation.log2 Real.logb
    have h1 : Real.log ((1 : ℝ) / 8) < 0 := by
      rw [Real.log_neg_iff (by norm_num : (0 : ℝ) < 1 / 8)]
      norm_num
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_neg_of_neg_of_pos h1 h2
  -- 指数 ¼·(-3) = -3/4 < 0
  have hexp : (1 : ℝ) / 4 * log2 ((1 : ℝ) / 8) < 0 := by
    have hq : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
    exact mul_neg_of_pos_of_neg hq hlog
  -- 1 < 8 且指数为负 ⇒ 8^指数 < 1
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp

/-- **主证否定理**：curvature_energy 不是全定义域严格递减。
    反例：a = 1 < b = 8，但 ce 1 < ce 8（故 ce 8 < ce 1 为假）。 -/
-- 层级：W1 严格（对全称命题的反例证否，无待证前提）。
theorem curvature_energy_not_strict_decreasing :
    ¬ (∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b), a < b → ce b hb < ce a ha) := by
  intro h
  have hh := h 1 8 (by norm_num) (by norm_num) (by norm_num)
  have hlt : ce 1 (by norm_num) < ce 8 (by norm_num) := by
    rw [ce_one, ce_eight]
    simpa using mul_lt_mul_of_pos_left rpow_eighth_lt_one
      (mul_pos weavingStiffnessBase_pos inverseAlpha_pos)
  linarith

/-- 反例的具体数值形式（不依赖函数别名）：
    ∃ a b, 0 < a ∧ 0 < b ∧ a < b ∧ curvature_energy a < curvature_energy b。 -/
-- 层级：W1 严格（显式给出 a = 1、b = 8 的反例计算）。
theorem curvature_energy_counterexample :
    ∃ (a b : ℕ) (ha : 0 < a) (hb : 0 < b), a < b ∧
      curvature_energy a ha < curvature_energy b hb :=
  ⟨1, 8, by norm_num, by norm_num, by norm_num, by
    show ce 1 (by norm_num) < ce 8 (by norm_num)
    rw [ce_one, ce_eight]
    simpa using mul_lt_mul_of_pos_left rpow_eighth_lt_one
      (mul_pos weavingStiffnessBase_pos inverseAlpha_pos)⟩

end CSQIT_W1.CurvatureEnergyRefutation
