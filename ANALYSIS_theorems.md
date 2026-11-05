# ANALYSIS · 定理层全量表（第九轮，机器抽取）

> 本文件由 `tools/extract_theorems.py` + `tools/build_analysis.py` 生成。
> **所有 Lean 原句均来自源码抽取（analysis_data.tsv），未手抄、未改写、未省略量词。**
> 公理集来自 `#print axioms` 全量审计（[analysis_axioms.log](analysis_axioms.log)，覆盖 474/474 条）。

## 0. 口径与分级规则

**证明方式四分**（互斥，规则见脚本头注释）：

| 级 | 含义 | 判据 |
|---|---|---|
| `D` | 定义展开 | 仅 `rfl` / `unfold` / `change` / `show`，无其他策略 |
| `C` | 有界计算 | `norm_num` / `decide` / `omega` / `ring` / `native_decide` 等，且无 P 特征词 |
| `S` | 化简 | `simp` / `simpa` / `rw` / `field_simp`，且无 P/C 特征词 |
| `P` | 真证明 | 含 `have/obtain/rcases/cases/induction/calc/linarith/constructor/refine/apply/...` |

`P` 优先：证明中出现结构性步骤即为 P（即使最后一步是 `rfl`）。
term-mode 证明若直接调用既有引理，也归 P（不是定义展开）。

**公理缩写**：`∅`=不依赖任何公理；`P`=propext；`Q`=Quot.sound；`c`=Classical.choice。
Lean/Mathlib 标准三公理 = `P+c+Q`。**全库 `sorryAx` = 0**（474/474 实测）。

**风险标记**：`OK`=抽取规则未发现异常（不等于人工终审）；`W`=陈述正确但措辞易被误读；
`R`=陈述有实质问题（本轮人工登记见 §5）。

## 1. 总量与分布

- 全库 `theorem`/`lemma` 总数：**474**（29 个源码模块；`AxiomAudit`/`AxiomAuditAll` 为纯审计文件，不计）
- 证明方式分布：**D 28 / C 201 / S 27 / P 218**
- 风险分布：**OK 436 / W 29 / R 9**
- 公理集分布：
  - `P+c+Q`：281 条
  - `P`：91 条
  - `∅`：91 条
  - `P+Q`：11 条

按模块：

| 模块 | 定理数 | D | C | S | P |
|---|---|---|---|---|---|
| AlgebraicTimeCircle | 14 | 0 | 1 | 1 | 12 |
| AttractorPrototype | 5 | 0 | 0 | 0 | 5 |
| AxiomDerivation | 5 | 1 | 0 | 0 | 4 |
| AxiomIndependence | 1 | 0 | 0 | 0 | 1 |
| AxionDarkEnergy | 4 | 1 | 1 | 0 | 2 |
| CSQITWeaver | 2 | 1 | 0 | 0 | 1 |
| CompilerAxioms | 6 | 0 | 0 | 2 | 4 |
| CoreCollapse | 8 | 0 | 1 | 2 | 5 |
| CrossConsistency | 17 | 0 | 16 | 0 | 1 |
| CurvatureEnergyRefutation | 5 | 0 | 3 | 0 | 2 |
| Declaration | 13 | 4 | 0 | 1 | 8 |
| Foundation | 75 | 10 | 34 | 6 | 25 |
| GenerationBridge | 4 | 1 | 3 | 0 | 0 |
| GravitationalAnomaly | 6 | 0 | 0 | 1 | 5 |
| GroupTheoreticOrigin | 41 | 1 | 23 | 0 | 17 |
| IndependenceCheck | 85 | 3 | 39 | 3 | 40 |
| Main | 2 | 0 | 0 | 0 | 2 |
| MinimalCost | 20 | 0 | 5 | 6 | 9 |
| ObserverLayering | 14 | 0 | 7 | 2 | 5 |
| PhysicalConnect | 8 | 0 | 2 | 0 | 6 |
| PhysicalPredictions | 33 | 1 | 16 | 1 | 15 |
| QuantumCorrection | 9 | 0 | 2 | 0 | 7 |
| QuantumTimeCircle | 4 | 0 | 1 | 0 | 3 |
| SequenceStructure | 43 | 0 | 24 | 2 | 17 |
| TopologicalTime | 4 | 1 | 0 | 0 | 3 |
| TwoAdicStructure | 25 | 1 | 20 | 0 | 4 |
| TwoAspect | 6 | 0 | 0 | 0 | 6 |
| TwoAspectNoFinite | 4 | 0 | 0 | 0 | 4 |
| WeaverPopulation | 11 | 3 | 3 | 0 | 5 |

## 2. 全量定理表

说明：`依赖` 列是证明块中出现的前序 theorem/lemma/def 名（词边界匹配，取前 8 个；
`(def)` 标记表示其为定义）。该列是**引用关系**，不是完整证明依赖图；
完整公理依赖见 `公理` 列。

### CSQIT_W1.AlgebraicTimeCircle

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0001 | `phase_angle_strictMono` | `theorem phase_angle_strictMono : StrictMono (fun n => (phase_angle n).val)` | P | phase_angle(def), projectiveScale_strictMono | P+c+Q | 模型内命题 | OK |
| T0002 | `curvature_energy_log_normal` | `lemma curvature_energy_log_normal (n : ℕ) (hn : 0 < n) : Real.log (curvature_energy n hn) = Real.log (weavingStiffnessBase * inverseAlpha) + ((1 : ℝ) / 4 * log2 ((n : ℝ) / 8)) * Real.log ((8 : ℝ) / n)` | P | curvature_energy(def), log2(def), weavingStiffnessBase_pos, inverseAlpha_pos | P+c+Q | 模型内命题 | OK |
| T0003 | `weaver_mass_scale_conditional` | `theorem weaver_mass_scale_conditional (h_64 : mass_scale_at_closure 64 (by norm_num) = 246.22) : mass_scale_at_closure 64 (by norm_num) = 246.22` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0004 | `time_reversal_symmetry_conditional` | `theorem time_reversal_symmetry_conditional (n : ℕ) (hn : 0 < n) (hn_840 : n < 840) (h_sym : curvature_energy (840 - n) (by omega) = curvature_energy n hn) : curvature_energy (840 - n) (by omega) = curvature_energy n hn` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0005 | `ourUniverse_period_eq_totalClosure` | `theorem ourUniverse_period_eq_totalClosure : OurUniverse.period = totalClosure` | P | totalClosure(def), totalClosure_eq_420 | P+c+Q | 模型内命题 | OK |
| T0006 | `weaver_modulation_amplitude_pos` | `theorem weaver_modulation_amplitude_pos : 0 < weaver_modulation_amplitude` | P | weaver_modulation_amplitude(def), totalClosure_pos, inverseAlpha_pos | P+c+Q | 模型内命题 | OK |
| T0007 | `weaver_modulation_amplitude_lt_1` | `theorem weaver_modulation_amplitude_lt_1 : weaver_modulation_amplitude < 1` | P | weaver_modulation_amplitude(def), totalClosure(def), inverseAlpha(def), totalClosure_pos, inverseAlpha_pos, totalClosure_eq_420, inverseAlpha_eq_137_036 | P+c+Q | 模型内命题 | OK |
| T0008 | `cp_phase_zero_at_dark_energy_closure` | `theorem cp_phase_zero_at_dark_energy_closure : observed_cp_phase 420 (by norm_num) = 0` | P | observed_cp_phase(def), weaver_calibration_vector(def), totalClosure(def), totalClosure_eq_420, inverseAlpha(def) | P+c+Q | 模型内命题 | OK |
| T0009 | `radial_modulation_at_dark_energy_closure` | `theorem radial_modulation_at_dark_energy_closure : (weaver_calibration_vector 420 (by norm_num)).1 = 1 + weaver_modulation_amplitude` | P | weaver_calibration_vector(def), weaver_modulation_amplitude(def), totalClosure(def), totalClosure_eq_420, inverseAlpha(def) | P+c+Q | 模型内命题 | OK |
| T0010 | `observed_energy_at_dark_energy_closure` | `theorem observed_energy_at_dark_energy_closure : observed_energy 420 (by norm_num) = curvature_energy 420 (by norm_num) * (1 + weaver_modulation_amplitude)` | S | observed_energy(def), radial_modulation_at_dark_energy_closure | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0011 | `cp_phase_zero_at_gut_closure` | `theorem cp_phase_zero_at_gut_closure : observed_cp_phase 840 (by norm_num) = 0` | P | observed_cp_phase(def), weaver_calibration_vector(def), totalClosure(def), totalClosure_eq_420, inverseAlpha(def) | P+c+Q | 模型内命题 | OK |
| T0012 | `strong_cp_naturalness_theorem` | `theorem strong_cp_naturalness_theorem (h_numeric : observed_cp_phase 8 (by norm_num) = 2.1e-5) : observed_cp_phase 8 (by norm_num) = 2.1e-5` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0013 | `weak_parity_violation_theorem` | `theorem weak_parity_violation_theorem (h_numeric : observed_cp_phase 64 (by norm_num) = 1.13e-4) : observed_cp_phase 64 (by norm_num) = 1.13e-4` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0014 | `strong_cp_phase_lt_weak_cp_phase` | `theorem strong_cp_phase_lt_weak_cp_phase (h_strong : observed_cp_phase 8 (by norm_num) = 2.1e-5) (h_weak : observed_cp_phase 64 (by norm_num) = 1.13e-4) : observed_cp_phase 8 (by norm_num) < observed_cp_phase 64 (by norm_num)` | C | — | P+c+Q | 数值计算（有限判定） | OK |

### CSQIT_W1.AttractorPrototype

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0015 | `lock_p1_eq_2` | `lemma lock_p1_eq_2 : ∀ p₁ p₂ p₃ p₄ : ℕ, p₁ ≥ 2 → p₂ > p₁ → p₃ > p₂ → p₄ > p₃ → alpha_integer_part p₁ p₂ p₄ = 137 → p₁ = 2` | P | alpha_integer_part(def) | P+c+Q | 模型内命题 | OK |
| T0016 | `lock_p2_eq_3` | `lemma lock_p2_eq_3 : ∀ p₂ p₄ : ℕ, p₂ > 2 → p₄ > p₂ → 2^p₂ + 2^p₄ = 136 → p₂ = 3` | P | — | P+c+Q | 模型内命题 | OK |
| T0017 | `lock_p4_eq_7` | `lemma lock_p4_eq_7 : ∀ p₄ : ℕ, p₄ > 3 → 2^p₄ = 128 → p₄ = 7` | P | — | P+c+Q | 模型内命题 | OK |
| T0018 | `lock_p3_eq_5` | `lemma lock_p3_eq_5 : ∀ p₃ : ℕ, alpha_fraction_eq 2 3 p₃ → p₃ = 5` | P | — | P+c+Q | 模型内命题 | OK |
| T0019 | `attractor_unique` | `theorem attractor_unique : ∀ p₁ p₂ p₃ p₄ : ℕ, p₁ ≥ 2 → p₂ > p₁ → p₃ > p₂ → p₄ > p₃ → alpha_integer_part p₁ p₂ p₄ = 137 → alpha_fraction_eq p₁ p₂ p₃ → p₁ = 2 ∧ p₂ = 3 ∧ p₃ = 5 ∧ p₄ = 7` | P | lock_p1_eq_2, alpha_integer_part(def), lock_p2_eq_3, lock_p4_eq_7, alpha_fraction_eq(def), lock_p3_eq_5 | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.AxiomDerivation

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0020 | `weave_fixed_point_unique` | `theorem weave_fixed_point_unique {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C] (α β : C) : @weave_fixed_point M C _ α → @weave_fixed_point M C _ β → α = β` | P | weave_fixed_point(def) | P+c+Q | 模型内命题 | OK |
| T0021 | `consensus_rate_eq_speedOfLight` | `theorem consensus_rate_eq_speedOfLight (n : ℕ) : consensus_propagation_rate n = speedOfLight n` | D | — | P+c+Q | 定义重述（无推理）；同义定义的重述（rfl） | W |
| T0022 | `consensus_rate_nonincreasing` | `theorem consensus_rate_nonincreasing (n : ℕ) : consensus_propagation_rate (n + 1) ≤ consensus_propagation_rate n` | P | speedOfLight_strictAnti | P+c+Q | 模型内命题 | OK |
| T0023 | `consensus_iterate_all_amplitude_equal` | `lemma consensus_iterate_all_amplitude_equal {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C] (net : Fin 8 → C) (i j : Fin 8) : Cx.amplitude (@consensus_iterate M C _ net i) = Cx.amplitude (@consensus_iterate M C _ net j)` | P | consensus_iterate(def), network_amplitude_product(def) | P+c+Q | 模型内命题 | OK |
| T0024 | `consensus_discrepancy_nonincreasing` | `theorem consensus_discrepancy_nonincreasing {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C] (net : Fin 8 → C) : @consensus_discrepancy M C _ _ (@consensus_iterate M C _ net) ≤ @consensus_discrepancy M C _ _ net` | P | consensus_iterate(def), consensus_iterate_all_amplitude_equal, consensus_discrepancy(def) | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.AxiomIndependence

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0025 | `minimal_core_collapse` | `theorem minimal_core_collapse {M C : Type*} [CA : MinimalCompilerAxiom M C] (α : C) : CA.input α = []` | P | — | P | 模型内命题 | OK |

### CSQIT_W1.AxionDarkEnergy

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0026 | `total_action_linear_decomposition` | `theorem total_action_linear_decomposition (φ : AxionField M) (g : ScaleMetricField M) (m_a η Λ_DE g₀ : ℝ) : total_coupled_action φ g m_a η Λ_DE g₀ = axion_kinetic_action φ m_a + dark_energy_friction_action g η Λ_DE + axion_DE_coupling_action φ g g₀ + topological_gap_action φ g` | C | total_coupled_action(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0027 | `axion_mass_topological_solution` | `theorem axion_mass_topological_solution (m_a : ℝ) (h_field_eq : m_a^2 = (Λ_QCD_topological^4 / axion_decay_constant^2) * (8 / totalClosure) * (1 / 137)) : m_a^2 = (Λ_QCD_topological^4 / axion_decay_constant^2) * (8 / totalClosure) * (1 / 137)` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0028 | `axion_mass_Hubble_locking` | `theorem axion_mass_Hubble_locking (m_a : ℝ) (h_pos : m_a ≥ 0) (h_numeric : m_a^2 = (1.03e-9)^2) : m_a = 1.03e-9` | P | — | P+c+Q | 模型内命题 | OK |
| T0029 | `axion_mass_prediction_value` | `theorem axion_mass_prediction_value : axion_mass_prediction = 1.03e-9` | D | — | P+c+Q | 定义重述（无推理）；定义 axion_mass_prediction 的字面重述（rfl），“prediction”无推导 | W |

### CSQIT_W1.CSQITWeaver

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0030 | `dark_energy_eq_of_state_conditional` | `theorem dark_energy_eq_of_state_conditional (h : w_DE = -1 + weaver_maintenance_cost) : w_DE = -1 + weaver_maintenance_cost` | P | — | P+c+Q | 模型内命题 | OK |
| T0031 | `weaver_phase_is_pi` | `theorem weaver_phase_is_pi : weaver_phase_on_circle = Real.pi` | D | — | P+c+Q | 定义重述（无推理）；定义 weaver_phase_on_circle 的字面重述（rfl） | W |

### CSQIT_W1.CompilerAxioms

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0032 | `core_collapse` | `theorem core_collapse [CA : CompilerAxiom M C] (α : C) : CA.input α = []` | P | — | P | 模型内命题 | OK |
| T0033 | `core_collapse_length_zero` | `theorem core_collapse_length_zero [CA : CompilerAxiom M C] (α : C) : (CA.input α).length = 0` | S | core_collapse | P | 化简重述（依赖既有引理） | OK |
| T0034 | `no_dependency` | `theorem no_dependency [CA : CompilerAxiom M C] (α : C) (x : M) : ¬ (x ∈ CA.input α)` | S | core_collapse | P | 化简重述（依赖既有引理） | OK |
| T0035 | `no_nonempty_dependency` | `theorem no_nonempty_dependency [CA : CompilerAxiom M C] : ¬ ∃ (α : C) (x : M), x ∈ CA.input α` | P | no_dependency | P | 模型内命题 | OK |
| T0036 | `core_collapse_independent_of_output` | `theorem core_collapse_independent_of_output [CA : CompilerAxiom M C] : ∀ (α : C), CA.input α = []` | P | core_collapse | P | 模型内命题；只是 core_collapse 的别名（exact），未证明“与 output 无关”的任何新内容 | W |
| T0037 | `compiler_theorem_summary` | `theorem compiler_theorem_summary [CA : CompilerAxiom M C] : (∀ α : C, CA.input α = []) ∧ (∀ α x, ¬ (x ∈ CA.input α)) ∧ (∀ α β γ, CA.compose (CA.compose α β) γ = CA.compose α (CA.compose β γ))` | P | core_collapse, no_dependency | P | 模型内命题；core_collapse + no_dependency + CA.assoc 的打包，未新增内容 | W |

### CSQIT_W1.CoreCollapse

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0038 | `input_must_be_empty` | `@[simp] theorem input_must_be_empty [A : AxiomA M C] (α : C) : A.input α = []` | P | — | P | 模型内命题 | OK |
| T0039 | `input_length_zero` | `@[simp] theorem input_length_zero [A : AxiomA M C] (α : C) : (A.input α).length = 0` | S | input_must_be_empty | P | 化简重述（依赖既有引理） | OK |
| T0040 | `no_causal_input` | `theorem no_causal_input [A : AxiomA M C] (α : C) (x : M) : ¬ (x ∈ A.input α)` | S | input_must_be_empty | P | 化简重述（依赖既有引理） | OK |
| T0041 | `no_satisfiable_weaving_premise` | `theorem no_satisfiable_weaving_premise {M C : Type*} [A : AxiomA M C] : ¬ ∃ (α : C) (x : M), x ∈ A.input α` | P | input_must_be_empty | P | 模型内命题 | OK |
| T0042 | `axiomD_weaving_premise_false` | `theorem axiomD_weaving_premise_false [A : AxiomA M C] (α β : C) : ¬ ((A.input β).length = (A.input α).length + 1)` | C | input_length_zero | P | 数值计算（有限判定） | OK |
| T0043 | `hypothetical_weaving_axiom_equivalent_to_true` | `theorem hypothetical_weaving_axiom_equivalent_to_true [A : AxiomA M C] (weaving_axiom : ∀ (α : C) (x : M), x ∈ A.input α → True) : (∀ (α : C) (x : M), x ∈ A.input α → True) ↔ True` | P | no_causal_input | P | 模型内命题 | OK |
| T0044 | `output_compose_is_right` | `theorem output_compose_is_right [A : AxiomA M C] (α β : C) : A.output (A.compose α β) = A.output β` | P | — | ∅ | 模型内命题 | OK |
| T0045 | `core_collapse_summary` | `theorem core_collapse_summary {M C : Type*} [A : AxiomA M C] : (∀ α : C, A.input α = []) ∧ (¬ ∃ α x, x ∈ A.input α) ∧ (∀ α β : C, ¬ ((A.input β).length = (A.input α).length + 1))` | P | input_must_be_empty, no_satisfiable_weaving_premise, axiomD_weaving_premise_false | P | 模型内命题 | OK |

### CSQIT_W1.CrossConsistency

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0046 | `base_e1` | `theorem base_e1 : (17 : ℤ) = 2 + 3 + 5 + 7` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0047 | `base_e4` | `theorem base_e4 : (210 : ℤ) = 2 * 3 * 5 * 7` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0048 | `base_N` | `theorem base_N : (420 : ℤ) = 4 * 3 * 5 * 7` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0049 | `alpha_int_part` | `theorem alpha_int_part : (128 + 8 + 1 : ℤ) = 137` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0050 | `alpha_fraction_cross` | `theorem alpha_fraction_cross : (9 : ℤ) * 250 = 9 * 250` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0051 | `alpha_fraction_denom` | `theorem alpha_fraction_denom : (2 : ℤ) * 125 = 250` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0052 | `Omega_b_cross` | `theorem Omega_b_cross : (20 : ℤ) * 21 = 420` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0053 | `Omega_Lambda_sq` | `theorem Omega_Lambda_sq : (289 : ℤ) = 17 * 17` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0054 | `Omega_Lambda_growth` | `theorem Omega_Lambda_growth : (17 : ℤ) = 16 + 1` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0055 | `Omega_DM_cross` | `theorem Omega_DM_cross : (111 : ℤ) * 140 = 420 * 37` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0056 | `Omega_sum_int` | `theorem Omega_sum_int : (20 : ℤ) + 289 + 111 = 420` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0057 | `duality` | `theorem duality : (9 : ℤ) * 250 = 250 * 9` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0058 | `M_P0_num_pos` | `theorem M_P0_num_pos : (14388780 : ℤ) > 0` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0059 | `M_P0_denom_pos` | `theorem M_P0_denom_pos : (2601 : ℤ) > 0` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0060 | `primes_pos` | `theorem primes_pos : (0 : ℤ) < 2 ∧ 0 < 3 ∧ 0 < 5 ∧ 0 < 7` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0061 | `derived_pos` | `theorem derived_pos : (0 : ℤ) < 9 ∧ 0 < 20 ∧ 0 < 111 ∧ 0 < 289 ∧ 0 < 420 ∧ 0 < 250` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0062 | `global_consistency_Z` | `theorem global_consistency_Z : (420 : ℤ) = 4 * 3 * 5 * 7 ∧ (17 : ℤ) = 2 + 3 + 5 + 7 ∧ (210 : ℤ) = 2 * 3 * 5 * 7 ∧ (128 + 8 + 1 : ℤ) = 137 ∧ (9 : ℤ) * 250 = 250 * 9 ∧ (20 : ℤ) * 21 = 420 ∧ (289 : ℤ) = 17 * 17 ∧ (17 : ℤ) = 16 + 1 ∧ (111 : ℤ) * 140 = 420 * 37 ∧ (20 : ℤ) + 289 + 111 = 420 ∧ (9 : ℤ) * 250 = 250 * 9 ∧ (14388780 : ℤ) > 0 ∧ (0 : ℤ) < 2 ∧ 0 < 3 ∧ 0 < 5 ∧ 0 < 7 ∧ (0 : ℤ) < 9 ∧ 0 < 20 ∧ 0 < 111 ∧ 0 < 289 ∧ 0 < 420` | P | base_N, base_e1, base_e4, alpha_int_part, alpha_fraction_cross, Omega_b_cross, Omega_Lambda_sq, Omega_Lambda_growth | ∅ | 模型内命题 | OK |

### CSQIT_W1.CurvatureEnergyRefutation

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0063 | `ce_eight` | `theorem ce_eight : ce 8 (by norm_num) = weavingStiffnessBase * inverseAlpha` | C | ce(def), curvature_energy(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0064 | `ce_one` | `theorem ce_one : ce 1 (by norm_num) = weavingStiffnessBase * inverseAlpha * ((8 : ℝ) ^ ((1 : ℝ) / 4 * log2 ((1 : ℝ) / 8)))` | C | ce(def), curvature_energy(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0065 | `rpow_eighth_lt_one` | `theorem rpow_eighth_lt_one : ((8 : ℝ) ^ ((1 : ℝ) / 4 * log2 ((1 : ℝ) / 8))) < 1` | P | log2(def) | P+c+Q | 模型内命题 | OK |
| T0066 | `curvature_energy_not_strict_decreasing` | `theorem curvature_energy_not_strict_decreasing : ¬ (∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b), a < b → ce b hb < ce a ha)` | P | ce(def), ce_one, ce_eight, rpow_eighth_lt_one, weavingStiffnessBase_pos, inverseAlpha_pos | P+c+Q | 模型内命题 | OK |
| T0067 | `curvature_energy_counterexample` | `theorem curvature_energy_counterexample : ∃ (a b : ℕ) (ha : 0 < a) (hb : 0 < b), a < b ∧ curvature_energy a ha < curvature_energy b hb` | C | ce(def), ce_one, ce_eight, rpow_eighth_lt_one, weavingStiffnessBase_pos, inverseAlpha_pos | P+c+Q | 数值计算（有限判定） | OK |

### CSQIT_W1.Declaration

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0068 | `declaration_closure0_eq_8` | `theorem declaration_closure0_eq_8 : closure_sequence_extended 0 = 8` | P | closure_sequence_extended_values | P | 模型内命题 | OK |
| T0069 | `declaration_closure1_eq_64` | `theorem declaration_closure1_eq_64 : closure_sequence_extended 1 = 64` | P | closure_sequence_extended_values | P | 模型内命题 | OK |
| T0070 | `declaration_totalClosure_eq_420` | `theorem declaration_totalClosure_eq_420 : totalClosure = 420` | P | totalClosure_eq_420 | ∅ | 模型内命题 | OK |
| T0071 | `declaration_p1_eq_2` | `theorem declaration_p1_eq_2 : mkBase.p1 = 2` | D | — | P+c+Q | 定义重述（无推理）；mkBase.p1 的定义重述（rfl） | W |
| T0072 | `declaration_p2_eq_3` | `theorem declaration_p2_eq_3 : mkBase.p2 = 3` | D | — | P+c+Q | 定义重述（无推理）；mkBase.p2 的定义重述（rfl） | W |
| T0073 | `declaration_p3_eq_5` | `theorem declaration_p3_eq_5 : mkBase.p3 = 5` | D | — | P+c+Q | 定义重述（无推理）；mkBase.p3 的定义重述（rfl） | W |
| T0074 | `declaration_p4_eq_7` | `theorem declaration_p4_eq_7 : mkBase.p4 = 7` | D | — | P+c+Q | 定义重述（无推理）；mkBase.p4 的定义重述（rfl） | W |
| T0075 | `declaration_inverseAlpha_eq` | `theorem declaration_inverseAlpha_eq : inverseAlpha = 137 + 9 / 250` | P | inverseAlpha_eq_137_036 | P+c+Q | 模型内命题 | OK |
| T0076 | `declaration_alpha_inv_mkBase_eq` | `theorem declaration_alpha_inv_mkBase_eq : alpha_inv mkBase = 137 + 9 / 250` | P | WeavingBase(def), alpha_inv_mkBase_eq_137p036 | P+c+Q | 模型内命题 | OK |
| T0077 | `declaration_attractor_unique` | `theorem declaration_attractor_unique : ∀ p₁ p₂ p₃ p₄ : ℕ, p₁ ≥ 2 → p₂ > p₁ → p₃ > p₂ → p₄ > p₃ → AttractorPrototype.alpha_integer_part p₁ p₂ p₄ = 137 → AttractorPrototype.alpha_fraction_eq p₁ p₂ p₃ → p₁ = 2 ∧ p₂ = 3 ∧ p₃ = 5 ∧ p₄ = 7` | P | attractor_unique | P+c+Q | 模型内命题 | OK |
| T0078 | `declaration_alpha_inv_consistency` | `theorem declaration_alpha_inv_consistency : alpha_inv mkBase = inverseAlpha` | S | WeavingBase(def), alpha_inv_mkBase_eq_137p036, inverseAlpha_eq_137_036 | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0079 | `declaration_e4_eq_210` | `theorem declaration_e4_eq_210 : e4 mkBase = 210` | P | WeavingBase(def), e4_mkBase_eq_210 | P+c+Q | 模型内命题 | OK |
| T0080 | `declaration_closureN_eq_2e4` | `theorem declaration_closureN_eq_2e4 : closure_N mkBase = 2 * e4 mkBase` | P | WeavingBase(def), closure_N_is_2_times_e4 | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.Foundation

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0081 | `amplitude_ne_zero` | `theorem amplitude_ne_zero {M C : Type*} [AxiomA M C] [Cx : AxiomC M C] (α : C) : Cx.amplitude α ≠ 0` | P | — | P+c+Q | 模型内命题 | OK |
| T0082 | `totalClosure_eq_420` | `theorem totalClosure_eq_420 : totalClosure = 420` | C | totalClosure(def), A4_order(def), A5_order(def), PSL27_order(def) | ∅ | 数值计算（有限判定） | OK |
| T0083 | `totalClosure_pos` | `theorem totalClosure_pos : 0 < totalClosure` | C | totalClosure_eq_420 | P+c+Q | 数值计算（有限判定） | OK |
| T0084 | `inverseAlpha_eq_137_036` | `theorem inverseAlpha_eq_137_036 : inverseAlpha = 137 + 9 / 250` | C | inverseAlpha(def), p1(def), p2(def), p3(def), p4(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0085 | `hubbleConstant_eq` | `theorem hubbleConstant_eq : hubbleConstant = (137 + 9 / 250) * 30 / 61` | D | — | P+c+Q | 定义重述（无推理） | OK |
| T0086 | `inverseAlpha_pos` | `theorem inverseAlpha_pos : 0 < inverseAlpha` | C | inverseAlpha_eq_137_036 | P+c+Q | 数值计算（有限判定） | OK |
| T0087 | `observerBridge_pos` | `theorem observerBridge_pos : 0 < observerBridge` | P | observerBridge(def), p1(def), p2(def), p3(def) | P+c+Q | 模型内命题 | OK |
| T0088 | `darkEnergyNum_pos` | `theorem darkEnergyNum_pos : 0 < darkEnergyNum` | C | darkEnergyNum(def), S(def), p1(def), p2(def), p3(def), p4(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0089 | `S_eq_17` | `theorem S_eq_17 : S = 17` | S | S(def), p1(def), p2(def), p3(def), p4(def) | P | 化简重述（依赖既有引理） | OK |
| T0090 | `darkEnergyNum_eq_289` | `theorem darkEnergyNum_eq_289 : darkEnergyNum = 289` | S | darkEnergyNum(def), S(def), p1(def), p2(def), p3(def), p4(def) | P | 化简重述（依赖既有引理） | OK |
| T0091 | `weavingStiffnessBase_pos` | `theorem weavingStiffnessBase_pos : 0 < weavingStiffnessBase` | P | weavingStiffnessBase(def), inverseAlpha_pos, observerBridge_pos, totalClosure_pos, darkEnergyNum_pos | P+c+Q | 模型内命题 | OK |
| T0092 | `projectiveScale_nonneg` | `lemma projectiveScale_nonneg (n : ℕ) : 0 ≤ projectiveScale n` | P | projectiveScale(def) | P+c+Q | 模型内命题 | OK |
| T0093 | `projectiveScale_strictMono` | `theorem projectiveScale_strictMono : StrictMono projectiveScale` | P | projectiveScale(def) | P+c+Q | 模型内命题 | OK |
| T0094 | `projectiveScale_lt_two_pi` | `theorem projectiveScale_lt_two_pi (n : ℕ) : projectiveScale n < 2 * Real.pi` | P | projectiveScale(def) | P+c+Q | 模型内命题 | OK |
| T0095 | `tendsto_n_over_n_plus_one` | `lemma tendsto_n_over_n_plus_one : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (nhds 1)` | P | — | P+c+Q | 模型内命题 | OK |
| T0096 | `projective_scale_tendsto_two_pi` | `lemma projective_scale_tendsto_two_pi : Tendsto projectiveScale atTop (nhds (2 * Real.pi))` | P | projectiveScale(def), tendsto_n_over_n_plus_one | P+c+Q | 模型内命题 | OK |
| T0097 | `speedOfLight_pos` | `theorem speedOfLight_pos (n : ℕ) : 0 < speedOfLight n` | P | speedOfLight(def) | P+c+Q | 模型内命题 | OK |
| T0098 | `speedOfLight_strictAnti` | `theorem speedOfLight_strictAnti : StrictAnti speedOfLight` | P | speedOfLight(def) | P+c+Q | 模型内命题 | OK |
| T0099 | `speedOfLight_tendsto_zero` | `theorem speedOfLight_tendsto_zero : Tendsto speedOfLight atTop (nhds 0)` | P | speedOfLight(def) | P+c+Q | 模型内命题 | OK |
| T0100 | `speedOfLight_current_eq` | `theorem speedOfLight_current_eq : speedOfLight_current = 2 * Real.pi / (((totalClosure : ℝ) + 1) ^ 2)` | D | speedOfLight_current(def), speedOfLight(def) | P+c+Q | 定义重述（无推理） | OK |
| T0101 | `speedOfLight_ratio` | `theorem speedOfLight_ratio (n1 n2 : ℕ) : speedOfLight n1 / speedOfLight n2 = (((n2 : ℝ) + 1) / ((n1 : ℝ) + 1)) ^ 2` | P | speedOfLight(def) | P+c+Q | 模型内命题 | OK |
| T0102 | `speedOfLight_same_n` | `theorem speedOfLight_same_n (n : ℕ) : speedOfLight n - speedOfLight n = 0` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0103 | `speedOfLight_QCD_ratio` | `theorem speedOfLight_QCD_ratio : speedOfLight 8 / speedOfLight totalClosure = (((totalClosure : ℝ) + 1) / (9 : ℝ)) ^ 2` | C | speedOfLight_ratio, totalClosure(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0104 | `entangled_iff_same_n` | `theorem entangled_iff_same_n (n1 n2 : ℕ) : entangled n1 n2 ↔ n1 = n2` | P | entangled(def), projectiveScale_strictMono | P+c+Q | 模型内命题 | OK |
| T0105 | `entangled_phaseDistance_zero` | `theorem entangled_phaseDistance_zero (n1 n2 : ℕ) : entangled n1 n2 → projectiveScale n1 - projectiveScale n2 = 0` | P | entangled(def) | P+c+Q | 模型内命题 | OK |
| T0106 | `entangled_same_speedOfLight` | `theorem entangled_same_speedOfLight (n1 n2 : ℕ) : entangled n1 n2 → speedOfLight n1 = speedOfLight n2` | P | entangled_iff_same_n | P+c+Q | 模型内命题 | OK |
| T0107 | `entangled_relative_speed_zero` | `theorem entangled_relative_speed_zero (n1 n2 : ℕ) : entangled n1 n2 → speedOfLight n1 - speedOfLight n2 = 0` | P | entangled_same_speedOfLight | P+c+Q | 模型内命题 | OK |
| T0108 | `entangled_is_equivalence` | `theorem entangled_is_equivalence : Equivalence entangled` | P | entangled(def) | P+c+Q | 模型内命题 | OK |
| T0109 | `closure_sequence_extended_values` | `theorem closure_sequence_extended_values : closure_sequence_extended 0 = 8 ∧ closure_sequence_extended 1 = 64 ∧ closure_sequence_extended 2 = 420 ∧ closure_sequence_extended 3 = 840 ∧ closure_sequence_extended 4 = 1680 ∧ closure_sequence_extended 5 = 3360 ∧ closure_sequence_extended 6 = 6720 ∧ closure_sequence_extended 7 = 13440` | S | closure_sequence_extended(def) | P | 化简重述（依赖既有引理） | OK |
| T0110 | `closure_sequence_extended_pos` | `theorem closure_sequence_extended_pos (k : ℕ) : 0 < closure_sequence_extended k` | P | closure_sequence_extended(def) | P+c+Q | 模型内命题 | OK |
| T0111 | `SU3_generators_eq_8` | `theorem SU3_generators_eq_8 : SU3_generators = 8` | C | SU3_generators(def) | P | 数值计算（有限判定） | OK |
| T0112 | `period2_eq_8` | `theorem period2_eq_8 : period2_element_count = 8` | D | — | ∅ | 定义重述（无推理）；period2_element_count 的定义重述（rfl） | W |
| T0113 | `period3_eq_8` | `theorem period3_eq_8 : period3_element_count = 8` | D | — | ∅ | 定义重述（无推理）；period3_element_count 的定义重述（rfl） | W |
| T0114 | `shell_n2_eq_8` | `theorem shell_n2_eq_8 : electron_shell_n2_orbitals = 8` | D | — | ∅ | 定义重述（无推理）；electron_shell_n2_orbitals 的定义重述（rfl） | W |
| T0115 | `closure8_eq_SU3_generators` | `theorem closure8_eq_SU3_generators : closure_sequence_extended 0 = SU3_generators` | C | — | P | 数值计算（有限判定） | OK |
| T0116 | `genetic_code_eq_64` | `theorem genetic_code_eq_64 : genetic_code_codons = 64` | C | genetic_code_codons(def) | P | 数值计算（有限判定） | OK |
| T0117 | `Fin8_closure_eq_64` | `theorem Fin8_closure_eq_64 : Fin8_closure = 64` | C | Fin8_closure(def) | P | 数值计算（有限判定） | OK |
| T0118 | `closure64_eq_genetic_code` | `theorem closure64_eq_genetic_code : closure_sequence_extended 1 = genetic_code_codons` | C | — | P | 数值计算（有限判定） | OK |
| T0119 | `closure64_eq_Fin8_closure` | `theorem closure64_eq_Fin8_closure : closure_sequence_extended 1 = Fin8_closure` | C | — | P | 数值计算（有限判定） | OK |
| T0120 | `codon_distribution_eq_420_over_7_plus_1` | `theorem codon_distribution_eq_420_over_7_plus_1 : ClosureMap64.meaningful_codons = totalClosure / 7 + 1` | C | meaningful_codons(def), totalClosure_eq_420 | ∅ | 数值计算（有限判定） | OK |
| T0121 | `totalClosure_eq_7_times_60` | `theorem totalClosure_eq_7_times_60 : totalClosure = 7 * 60` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0122 | `totalClosure_eq_8_times_52_plus_4` | `theorem totalClosure_eq_8_times_52_plus_4 : totalClosure = 8 * 52 + 4` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0123 | `totalClosure_over_8_eq_52p5` | `theorem totalClosure_over_8_eq_52p5 : (totalClosure : ℝ) / 8 = 52.5` | C | totalClosure_eq_420 | P+c+Q | 数值计算（有限判定） | OK |
| T0124 | `closure840_eq_2_times_420` | `theorem closure840_eq_2_times_420 : closure_sequence_extended 3 = 2 * totalClosure` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0125 | `triple_group_lcm_eq_840` | `theorem triple_group_lcm_eq_840 : triple_group_lcm = 840` | C | triple_group_lcm(def), A4_order(def), A5_order(def), PSL27_order(def) | ∅ | 数值计算（有限判定） | OK |
| T0126 | `closure840_eq_triple_group_lcm` | `theorem closure840_eq_triple_group_lcm : closure_sequence_extended 3 = triple_group_lcm` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0127 | `closure8_plus_64_eq_72` | `theorem closure8_plus_64_eq_72 : closure8_plus_closure64 = 72` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0128 | `closure8_plus_64_eq_hafnium` | `theorem closure8_plus_64_eq_hafnium : closure8_plus_closure64 = hafnium_atomic_number` | S | closure8_plus_64_eq_72 | ∅ | 化简重述（依赖既有引理） | OK |
| T0129 | `closure8_times_64_eq_512` | `theorem closure8_times_64_eq_512 : closure8_times_closure64 = 512` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0130 | `closure420_minus_64_eq_356` | `theorem closure420_minus_64_eq_356 : closure420_minus_closure64 = 356` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0131 | `closure840_minus_420_eq_420` | `theorem closure840_minus_420_eq_420 : closure840_minus_closure420 = 420` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0132 | `closure840_over_8_eq_105` | `theorem closure840_over_8_eq_105 : closure840_over_closure8 = 105` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0133 | `closure8_times_7_eq_56` | `theorem closure8_times_7_eq_56 : closure8_times_7 = 56` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0134 | `closure8_times_7_eq_barium` | `theorem closure8_times_7_eq_barium : closure8_times_7 = barium_atomic_number` | S | closure8_times_7_eq_56 | ∅ | 化简重述（依赖既有引理） | OK |
| T0135 | `closure64_over_8_eq_8` | `theorem closure64_over_8_eq_8 : closure64_over_closure8 = 8` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0136 | `closure64_over_8_eq_p1_cube` | `theorem closure64_over_8_eq_p1_cube : closure64_over_closure8 = p1 ^ 3` | S | closure64_over_closure8(def), p1(def), closure_sequence_extended_values | P | 化简重述（依赖既有引理） | OK |
| T0137 | `closure840_over_420_eq_2` | `theorem closure840_over_420_eq_2 : closure840_over_closure420 = 2` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0138 | `period1_eq_closure8_div_4` | `theorem period1_eq_closure8_div_4 : period1_elements = closure_sequence_extended 0 / 4` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0139 | `period2_eq_closure8` | `theorem period2_eq_closure8 : period2_elements = closure_sequence_extended 0` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0140 | `period3_eq_closure8` | `theorem period3_eq_closure8 : period3_elements = closure_sequence_extended 0` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0141 | `total_periods_eq_7` | `theorem total_periods_eq_7 : total_periods = 7` | D | — | ∅ | 定义重述（无推理）；total_periods 的定义重述（rfl） | W |
| T0142 | `periods_times_A5_eq_totalClosure` | `theorem periods_times_A5_eq_totalClosure : total_periods * A5_order = totalClosure` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0143 | `periods_times_totalClosure_eq_2940` | `theorem periods_times_totalClosure_eq_2940 : total_periods * totalClosure = 2940` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0144 | `weavingStiffnessBase_pos` | `theorem weavingStiffnessBase_pos : 0 < weavingStiffnessBase` | P | weavingStiffnessBase(def), inverseAlpha(def), inverseAlpha_pos, observerBridge(def), observerBridge_pos, totalClosure(def), totalClosure_pos | P+c+Q | 模型内命题 | OK |
| T0145 | `timeCircleCircumference_pos` | `theorem timeCircleCircumference_pos : 0 < timeCircleCircumference` | P | timeCircleCircumference(def) | P+c+Q | 模型内命题 | OK |
| T0146 | `totalClosure_prime_factorization` | `theorem totalClosure_prime_factorization : (totalClosure : ℕ) = 2 ^ 2 * 3 * 5 * 7` | C | totalClosure_eq_420 | P | 数值计算（有限判定） | OK |
| T0147 | `spinNetworkExponent_eq_5` | `theorem spinNetworkExponent_eq_5 : spinNetworkExponent = 5` | D | — | ∅ | 定义重述（无推理）；spinNetworkExponent 的定义重述（rfl） | W |
| T0148 | `spinNetworkDimension_pos` | `theorem spinNetworkDimension_pos : 0 < spinNetworkDimension` | P | spinNetworkDimension(def), totalClosure_pos, spinNetworkExponent(def) | P+c+Q | 模型内命题 | OK |
| T0149 | `planckMass_pos` | `theorem planckMass_pos (n : ℕ) : 0 < planckMass n` | P | planckMass(def), weavingStiffnessBase(def), weavingStiffnessBase_pos, timeCircleCircumference(def), timeCircleCircumference_pos, totalClosure(def), spinNetworkExponent(def), totalClosure_pos | P+c+Q | 模型内命题 | OK |
| T0150 | `weavingStiffnessBase_factorization` | `theorem weavingStiffnessBase_factorization : weavingStiffnessBase = inverseAlpha * observerBridge * (totalClosure : ℝ) / 289` | D | — | P+c+Q | 定义重述（无推理） | W |
| T0151 | `timeCircleCircumference_from_topology` | `theorem timeCircleCircumference_from_topology : timeCircleCircumference = 2 * Real.pi` | D | — | P+c+Q | 定义重述（无推理）；timeCircleCircumference 的定义重述（rfl） | W |
| T0152 | `meaningfulCodons_from_closure` | `theorem meaningfulCodons_from_closure : (meaningful_codons : ℝ) = (totalClosure : ℝ) / 7 + 1` | P | meaningful_codons(def), totalClosure(def), totalClosure_eq_420 | P+c+Q | 模型内命题 | OK |
| T0153 | `planckMass_full_expansion` | `theorem planckMass_full_expansion (n : ℕ) : planckMass n = (inverseAlpha * observerBridge * (totalClosure : ℝ) / 289) * Real.sqrt (timeCircleCircumference * (totalClosure : ℝ) ^ spinNetworkExponent) / ((n : ℝ) + 1)` | D | planckMass(def), weavingStiffnessBase(def) | P+c+Q | 定义重述（无推理） | OK |
| T0154 | `gravitationalConstant_pos` | `theorem gravitationalConstant_pos (n : ℕ) : 0 < gravitationalConstant n` | P | gravitationalConstant(def), speedOfLight_pos, planckMass_pos | P+c+Q | 模型内命题 | OK |
| T0155 | `planckMass_sqrt_c_over_G` | `theorem planckMass_sqrt_c_over_G (n : ℕ) : planckMass n = Real.sqrt (speedOfLight n / gravitationalConstant n)` | P | speedOfLight(def), speedOfLight_pos, gravitationalConstant(def), gravitationalConstant_pos, planckMass(def), planckMass_pos | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.GenerationBridge

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0156 | `A4_order_decompose` | `theorem A4_order_decompose : A4_order_B mkBase = 2^2 * 3` | C | A4_order_B(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0157 | `A5_order_decompose` | `theorem A5_order_decompose : A5_order_B mkBase = 2^2 * 3 * 5` | C | A5_order_B(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0158 | `PSL27_order_decompose` | `theorem PSL27_order_decompose : PSL27_order_B mkBase = 2^3 * 3 * 7` | C | PSL27_order_B(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0159 | `hurwitz_orders_eq_base_subset` | `theorem hurwitz_orders_eq_base_subset : hurwitzOrders = [mkBase.p1, mkBase.p2, mkBase.p4]` | D | — | P+c+Q | 定义重述（无推理）；自定义列表与基底字段的字面相等（rfl） | W |

### CSQIT_W1.GravitationalAnomaly

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0160 | `weave_curvature_pos` | `theorem weave_curvature_pos (n : ℕ) : 0 < weave_curvature n` | P | weave_curvature(def) | P+c+Q | 模型内命题 | OK |
| T0161 | `weave_curvature_strictly_decreasing` | `theorem weave_curvature_strictly_decreasing (n : ℕ) : weave_curvature (n + 1) < weave_curvature n` | P | weave_curvature(def) | P+c+Q | 模型内命题 | OK |
| T0162 | `curvature_jump_pos` | `theorem curvature_jump_pos (n : ℕ) : 0 < curvature_jump n` | P | curvature_jump(def), weave_curvature_strictly_decreasing | P+c+Q | 模型内命题 | OK |
| T0163 | `curvature_jump_at_8_conditional` | `theorem curvature_jump_at_8_conditional (h_jump : curvature_jump 8 = weavingStiffnessBase * (2 * Real.pi / 7) ^ 2 / (8 * inverseAlpha)) : curvature_jump 8 = weavingStiffnessBase * (2 * Real.pi / 7) ^ 2 / (8 * inverseAlpha)` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0164 | `curvature_jump_at_420_conditional` | `theorem curvature_jump_at_420_conditional (h_omega : ℝ) (h_proportional : curvature_jump 420 = h_omega * weavingStiffnessBase) : curvature_jump 420 = h_omega * weavingStiffnessBase` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0165 | `gravitational_anomaly_zero` | `theorem gravitational_anomaly_zero : gravitational_anomaly 0 = 0` | S | gravitational_anomaly(def) | P+c+Q | 化简重述（依赖既有引理） | OK |

### CSQIT_W1.GroupTheoreticOrigin

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0166 | `p1_common_to_all_groups` | `theorem p1_common_to_all_groups : p1 ∣ A4_order ∧ p1 ∣ A5_order ∧ p1 ∣ PSL27_order` | P | — | P | 模型内命题 | OK |
| T0167 | `p2_common_to_all_groups` | `theorem p2_common_to_all_groups : p2 ∣ A4_order ∧ p2 ∣ A5_order ∧ p2 ∣ PSL27_order` | P | — | P | 模型内命题 | OK |
| T0168 | `p3_unique_to_A5` | `theorem p3_unique_to_A5 : p3 ∣ A5_order ∧ ¬(p3 ∣ A4_order) ∧ ¬(p3 ∣ PSL27_order)` | P | — | P | 模型内命题 | OK |
| T0169 | `p4_unique_to_PSL27` | `theorem p4_unique_to_PSL27 : p4 ∣ PSL27_order ∧ ¬(p4 ∣ A4_order) ∧ ¬(p4 ∣ A5_order)` | P | — | P | 模型内命题 | OK |
| T0170 | `baseP_is_union_of_group_prime_factors` | `theorem baseP_is_union_of_group_prime_factors : ({p1, p2, p3, p4} : Finset ℕ) = ({2, 3, 5, 7} : Finset ℕ)` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0171 | `triangle_233_is_spherical` | `theorem triangle_233_is_spherical : (1 : ℚ) / 2 + 1 / 3 + 1 / 3 > 1` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0172 | `triangle_235_is_compact_hurwitz` | `theorem triangle_235_is_compact_hurwitz : (1 : ℚ) / 2 + 1 / 3 + 1 / 5 > 1` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0173 | `triangle_237_is_hyperbolic` | `theorem triangle_237_is_hyperbolic : (1 : ℚ) / 2 + 1 / 3 + 1 / 7 < 1` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0174 | `three_triangle_types_distinct` | `theorem three_triangle_types_distinct : (1 : ℚ)/2 + 1/3 + 1/3 > 1 ∧ (1 : ℚ)/2 + 1/3 + 1/5 > 1 ∧ (1 : ℚ)/2 + 1/3 + 1/7 < 1` | P | triangle_233_is_spherical, triangle_235_is_compact_hurwitz, triangle_237_is_hyperbolic | P+c+Q | 模型内命题 | OK |
| T0175 | `three_minimal_quotient_orders` | `theorem three_minimal_quotient_orders : A4_order = 12 ∧ A5_order = 60 ∧ PSL27_order = 168` | P | — | ∅ | 模型内命题 | OK |
| T0176 | `three_quotient_prime_factors` | `theorem three_quotient_prime_factors : A4_order = 2^2 * 3 ∧ A5_order = 2^2 * 3 * 5 ∧ PSL27_order = 2^3 * 3 * 7` | P | — | P | 模型内命题 | OK |
| T0177 | `three_triangle_quotients_give_baseP` | `theorem three_triangle_quotients_give_baseP : ({p1, p2, p3, p4} : Finset ℕ) = ({2, 3} : Finset ℕ) ∪ ({2, 3, 5} : Finset ℕ) ∪ ({2, 3, 7} : Finset ℕ)` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0178 | `baryon_numerator_eq_A5_3cycle_count` | `theorem baryon_numerator_eq_A5_3cycle_count : baryon_numerator = A5_order / 3` | C | baryon_numerator(def), A5_order(def) | P | 数值计算（有限判定） | OK |
| T0179 | `Omega_b_eq_20_div_420` | `theorem Omega_b_eq_20_div_420 : (baryon_numerator : ℚ) / totalClosure = 20 / 420` | P | totalClosure(def), totalClosure_eq_420, baryon_numerator(def) | P+c+Q | 模型内命题 | OK |
| T0180 | `dark_energy_eq_S_sq` | `theorem dark_energy_eq_S_sq : darkEnergyNumerator = S ^ 2` | D | — | P | 定义重述（无推理）；darkEnergyNumerator 的定义重述（rfl） | W |
| T0181 | `Omega_Lambda_eq_289_div_420` | `theorem Omega_Lambda_eq_289_div_420 : (darkEnergyNumerator : ℚ) / totalClosure = 289 / 420` | P | totalClosure(def), totalClosure_eq_420, darkEnergyNumerator(def), darkEnergyNum(def), S(def), p1(def), p2(def), p3(def) | P+c+Q | 模型内命题 | OK |
| T0182 | `dark_matter_eq_111` | `theorem dark_matter_eq_111 : darkMatterNumerator = 111` | C | darkMatterNumerator(def), A5_order(def), S(def), p1(def), p2(def), p3(def), p4(def) | P | 数值计算（有限判定） | OK |
| T0183 | `dark_matter_eq_3_times_S_plus_baryon` | `theorem dark_matter_eq_3_times_S_plus_baryon : darkMatterNumerator = 3 * (S + baryon_numerator)` | C | darkMatterNumerator(def), A5_order(def), S(def), baryon_numerator(def), p1(def), p2(def), p3(def), p4(def) | P | 数值计算（有限判定） | OK |
| T0184 | `Omega_DM_eq_111_div_420` | `theorem Omega_DM_eq_111_div_420 : (darkMatterNumerator : ℚ) / totalClosure = 111 / 420` | P | totalClosure(def), totalClosure_eq_420, darkMatterNumerator(def), A5_order(def), S(def), p1(def), p2(def), p3(def) | P+c+Q | 模型内命题 | OK |
| T0185 | `three_locks_sum_eq_total` | `theorem three_locks_sum_eq_total : baryon_numerator + darkMatterNumerator + darkEnergyNumerator = totalClosure` | C | totalClosure_eq_420, baryon_numerator(def), darkMatterNumerator(def), darkEnergyNumerator(def), darkEnergyNum(def), A5_order(def), S(def), p1(def) | P | 数值计算（有限判定） | OK |
| T0186 | `three_locks_sum_eq_one` | `theorem three_locks_sum_eq_one : (baryon_numerator : ℚ) / totalClosure + (darkMatterNumerator : ℚ) / totalClosure + (darkEnergyNumerator : ℚ) / totalClosure = 1` | P | baryon_numerator(def), darkMatterNumerator(def), darkEnergyNumerator(def), totalClosure(def), three_locks_sum_eq_total, totalClosure_pos | P+c+Q | 模型内命题 | OK |
| T0187 | `DM_plus_DE_eq_baryon_sq` | `theorem DM_plus_DE_eq_baryon_sq : darkMatterNumerator + darkEnergyNumerator = baryon_numerator ^ 2` | C | darkMatterNumerator(def), darkEnergyNumerator(def), baryon_numerator(def), darkEnergyNum(def), A5_order(def), S(def), p1(def), p2(def) | P | 数值计算（有限判定） | OK |
| T0188 | `S_plus_baryon_eq_37` | `theorem S_plus_baryon_eq_37 : S + baryon_numerator = 37` | C | S(def), baryon_numerator(def), p1(def), p2(def), p3(def), p4(def) | P | 数值计算（有限判定） | OK |
| T0189 | `v11_Omega_b_eq_strict` | `theorem v11_Omega_b_eq_strict : (1 : ℚ) / (p2 * p4) = (baryon_numerator : ℚ) / totalClosure` | P | totalClosure(def), totalClosure_eq_420, baryon_numerator(def), p2(def), p4(def) | P+c+Q | 模型内命题 | OK |
| T0190 | `v11_Omega_DM_eq_strict` | `theorem v11_Omega_DM_eq_strict : (1 : ℚ) / 4 + 1 / (p1 * p3 * p4) = (darkMatterNumerator : ℚ) / totalClosure` | P | totalClosure(def), totalClosure_eq_420, darkMatterNumerator(def), A5_order(def), S(def), p1(def), p2(def), p3(def) | P+c+Q | 模型内命题 | OK |
| T0191 | `v11_Omega_Lambda_eq_strict` | `theorem v11_Omega_Lambda_eq_strict : (1 : ℚ) - 1 / (p2 * p4) - (1 / 4 + 1 / (p1 * p3 * p4)) = (darkEnergyNumerator : ℚ) / totalClosure` | P | totalClosure(def), totalClosure_eq_420, darkEnergyNumerator(def), darkEnergyNum(def), S(def), p1(def), p2(def), p3(def) | P+c+Q | 模型内命题 | OK |
| T0192 | `ideal_count_eq_137` | `theorem ideal_count_eq_137 : idealCount = 137` | C | idealCount(def), p1(def), p2(def), p3(def), p4(def) | P | 数值计算（有限判定） | OK |
| T0193 | `measurement_cost_eq_9_250` | `theorem measurement_cost_eq_9_250 : measurementCost = 9 / 250` | C | measurementCost(def), p1(def), p2(def), p3(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0194 | `inverseAlpha_from_group_theory` | `theorem inverseAlpha_from_group_theory : inverseAlpha = (idealCount : ℝ) + measurementCost` | C | inverseAlpha_eq_137_036, ideal_count_eq_137, measurement_cost_eq_9_250 | P+c+Q | 数值计算（有限判定） | OK |
| T0195 | `inverseAlpha_all_from_baseP` | `theorem inverseAlpha_all_from_baseP : ∃ (a b c d e f g : ℕ), idealCount = a ^ g + a ^ b + c ∧ measurementCost = (d : ℝ) ^ 2 / ((e : ℝ) * (f : ℝ) ^ 3) ∧ {a, b, c, d, e, f} ⊆ ({p1, p2, p3, p4} : Finset ℕ)` | P | p1(def), p3(def), p2(def), p4(def), idealCount(def), measurementCost(def) | P+c+Q | 模型内命题 | OK |
| T0196 | `PSL27_max_irrep_eq_closure0` | `theorem PSL27_max_irrep_eq_closure0 : List.max? PSL27_irrep_dims = some (closure_sequence_extended 0)` | P | PSL27_irrep_dims(def) | ∅ | 模型内命题 | OK |
| T0197 | `PSL27_has_p4` | `theorem PSL27_has_p4 : 7 ∈ PSL27_irrep_dims` | C | — | P+Q | 数值计算（有限判定） | OK |
| T0198 | `PSL27_has_p2` | `theorem PSL27_has_p2 : 3 ∈ PSL27_irrep_dims` | C | — | P+Q | 数值计算（有限判定） | OK |
| T0199 | `A5_max_irrep_eq_p3` | `theorem A5_max_irrep_eq_p3 : List.max? A5_irrep_dims = some p3` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0200 | `A4_max_irrep_eq_p2` | `theorem A4_max_irrep_eq_p2 : List.max? A4_irrep_dims = some p2` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0201 | `three_max_irreps_eq_baseP_and_closure0` | `theorem three_max_irreps_eq_baseP_and_closure0 : ({p2, p3, closure_sequence_extended 0} : Finset ℕ) = ({3, 5, 8} : Finset ℕ)` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0202 | `PSL27_cc_sum_eq_order` | `theorem PSL27_cc_sum_eq_order : PSL27_cc_sizes.sum = PSL27_order` | C | PSL27_cc_sizes(def), PSL27_order(def) | P | 数值计算（有限判定） | OK |
| T0203 | `PSL27_first3_cc_sum_eq_closure1` | `theorem PSL27_first3_cc_sum_eq_closure1 : (PSL27_cc_sizes.take 3).sum = closure_sequence_extended 1` | C | PSL27_cc_sizes(def), closure_sequence_extended(def) | P | 数值计算（有限判定） | OK |
| T0204 | `PSL27_first3_cc_from_baseP` | `theorem PSL27_first3_cc_from_baseP : (PSL27_cc_sizes.take 3).toFinset = ({1, p2 * p4, p1 * p2 * p4} : Finset ℕ)` | C | PSL27_cc_sizes(def), p1(def), p2(def), p3(def), p4(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0205 | `scale_rational_eq_53_50` | `theorem scale_rational_eq_53_50 : planckMass_scale_rational = 53 / 50` | C | planckMass_scale_rational(def), S(def), p1(def), p2(def), p3(def), p4(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0206 | `scale_rational_all_from_baseP` | `theorem scale_rational_all_from_baseP : ∃ (num den : ℤ), planckMass_scale_rational = (num : ℚ) / (den : ℚ) ∧ num = (p2 : ℤ) * (S : ℤ) + (p1 : ℤ) ∧ den = (p1 : ℤ) * (p3 : ℤ) ^ 2` | P | p2(def), S(def), p1(def), p3(def), planckMass_scale_rational(def) | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.IndependenceCheck

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0207 | `instances_differ` | `theorem instances_differ : instNatAdd.compose 0 1 ≠ instNatLeft.compose 0 1` | P | instNatAdd(def), instNatLeft(def) | ∅ | 模型内命题 | OK |
| T0208 | `axioms_hold_for_all_params` | `theorem axioms_hold_for_all_params (g4 g5 g7 : ℕ) : Nonempty (CompilerAxiom ℕ ℕ)` | P | instNatAdd(def) | ∅ | 模型内命题 | OK |
| T0209 | `paramClosure_matches_totalClosure` | `theorem paramClosure_matches_totalClosure : paramClosure 12 60 168 = CSQIT_W1.Foundation.totalClosure` | C | totalClosure_eq_420, paramClosure(def) | ∅ | 数值计算（有限判定） | OK |
| T0210 | `paramClosure_13_60_168_eq_5460` | `theorem paramClosure_13_60_168_eq_5460 : paramClosure 13 60 168 = 5460` | C | paramClosure(def) | ∅ | 数值计算（有限判定） | OK |
| T0211 | `group_orders_unconstrained` | `theorem group_orders_unconstrained : (∀ g4 g5 g7 : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧ paramClosure 12 60 168 ≠ paramClosure 13 60 168` | C | axioms_hold_for_all_params, paramClosure_matches_totalClosure, paramClosure_13_60_168_eq_5460 | ∅ | 数值计算（有限判定） | OK |
| T0212 | `paramBridge_2_3_5_eq_250_9` | `theorem paramBridge_2_3_5_eq_250_9 : paramBridge 2 3 5 = 250 / 9` | C | paramBridge(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0213 | `paramBridge_2_3_7_eq_686_9` | `theorem paramBridge_2_3_7_eq_686_9 : paramBridge 2 3 7 = 686 / 9` | C | paramBridge(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0214 | `observer_bridge_unconstrained` | `theorem observer_bridge_unconstrained : (∀ a b c : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧ paramBridge 2 3 5 ≠ paramBridge 2 3 7` | C | axioms_hold_for_all_params, paramBridge_2_3_5_eq_250_9, paramBridge_2_3_7_eq_686_9 | P+c+Q | 数值计算（有限判定） | OK |
| T0215 | `no_determiner` | `theorem no_determiner {V P : Type} (model : P → FieldValueModel V) (h_fields : ∀ p q : P, (model p).1 = (model q).1) (p₁ p₂ : P) (h_values : (model p₁).2 ≠ (model p₂).2) : ¬ ∃ f : CompilerAxiom ℕ ℕ → V, ∀ p : P, f (model p).1 = (model p).2` | P | — | ∅ | 模型内命题 | OK |
| T0216 | `paramClosure_12_60_168_ne_13_60_168` | `theorem paramClosure_12_60_168_ne_13_60_168 : paramClosure 12 60 168 ≠ paramClosure 13 60 168` | C | paramClosure_matches_totalClosure, paramClosure_13_60_168_eq_5460 | ∅ | 数值计算（有限判定） | OK |
| T0217 | `closure_not_determined_by_fields` | `theorem closure_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ, ∀ p : ℕ × ℕ × ℕ, f (closureModel p).1 = (closureModel p).2` | P | no_determiner, closureModel(def), paramClosure(def), paramClosure_12_60_168_ne_13_60_168 | ∅ | 模型内命题 | OK |
| T0218 | `order12_not_determined_by_fields` | `theorem order12_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ, ∀ g : ℕ, f (orderModel4 g).1 = (orderModel4 g).2` | P | no_determiner, orderModel4(def), paramClosure(def), paramClosure_12_60_168_ne_13_60_168 | ∅ | 模型内命题 | OK |
| T0219 | `order60_not_determined_by_fields` | `theorem order60_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ, ∀ g : ℕ, f (orderModel5 g).1 = (orderModel5 g).2` | C | no_determiner, orderModel5(def), paramClosure(def) | ∅ | 数值计算（有限判定） | OK |
| T0220 | `order168_not_determined_by_fields` | `theorem order168_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ, ∀ g : ℕ, f (orderModel7 g).1 = (orderModel7 g).2` | C | no_determiner, orderModel7(def), paramClosure(def) | ∅ | 数值计算（有限判定） | OK |
| T0221 | `bridge_not_determined_by_fields` | `theorem bridge_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℚ, ∀ c : ℕ, f (bridgeModel c).1 = (bridgeModel c).2` | C | no_determiner, bridgeModel(def), paramBridge(def), paramBridge_2_3_5_eq_250_9, paramBridge_2_3_7_eq_686_9 | P+c+Q | 数值计算（有限判定） | OK |
| T0222 | `paramAlphaInv_2_3_5_7_eq` | `theorem paramAlphaInv_2_3_5_7_eq : paramAlphaInv 2 3 5 7 = 137 + 9 / 250` | C | paramAlphaInv(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0223 | `alpha_inv_not_determined_by_fields` | `theorem alpha_inv_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℚ, ∀ p : ℕ × ℕ × ℕ × ℕ, f (alphaModel p).1 = (alphaModel p).2` | C | no_determiner, alphaModel(def), paramAlphaInv(def), paramAlphaInv_2_3_5_7_eq | P+c+Q | 数值计算（有限判定） | OK |
| T0224 | `level64_not_determined_by_fields` | `theorem level64_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ, ∀ e : ℕ, f (levelModel e).1 = (levelModel e).2` | C | no_determiner, levelModel(def) | P | 数值计算（有限判定） | OK |
| T0225 | `forty_two_unique_of_base` | `theorem forty_two_unique_of_base (B : WeavingBase) (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) : (e1 B) ^ 2 - e3 B = 42` | C | e1(def), e3(def) | P | 数值计算（有限判定）；名字含 unique，但陈述是“给定基底= (2,3,5,7) 后 42 被强制”；唯一性指给定输入后的值唯一，不是基底唯一 | W |
| T0226 | `one_o_five_unique_of_base` | `theorem one_o_five_unique_of_base (B : WeavingBase) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) : B.p2 * B.p3 * B.p4 = 105` | S | — | P | 化简重述（依赖既有引理） | OK |
| T0227 | `two_eighty_nine_unique_of_base` | `theorem two_eighty_nine_unique_of_base (B : WeavingBase) (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) : (e1 B) ^ 2 = 289` | C | e1(def) | P | 数值计算（有限判定） | OK |
| T0228 | `eight_unique_of_base` | `theorem eight_unique_of_base (B : WeavingBase) (h₁ : B.p1 = 2) : B.p1 ^ 3 = 8` | C | — | P | 数值计算（有限判定） | OK |
| T0229 | `eight_forty_unique_of_orders` | `theorem eight_forty_unique_of_orders (g4 g5 g7 : ℕ) (h₄ : g4 = 12) (h₅ : g5 = 60) (h₇ : g7 = 168) : Nat.lcm (Nat.lcm g4 g5) g7 = 840 ∧ 840 = 2 * CSQIT_W1.Foundation.totalClosure` | P | totalClosure_eq_420 | ∅ | 模型内命题 | OK |
| T0230 | `totalClosure_unique_of_orders` | `theorem totalClosure_unique_of_orders (g4 g5 g7 : ℕ) (h₄ : g4 = 12) (h₅ : g5 = 60) (h₇ : g7 = 168) : paramClosure g4 g5 g7 = 420` | P | paramClosure_matches_totalClosure | ∅ | 模型内命题 | OK |
| T0231 | `omega_Lambda_encoding_unique_of_base` | `theorem omega_Lambda_encoding_unique_of_base (B : WeavingBase) (hB : e1 B = 17) : ((e1 B) ^ 2 : ℚ) / ((Nat.lcm (Nat.lcm 12 60) 168 / 2 : ℕ) : ℚ) = 289 / 420` | P | — | P+c+Q | 模型内命题 | OK |
| T0232 | `hubbleModel_30_eq_hubbleConstant` | `theorem hubbleModel_30_eq_hubbleConstant : (hubbleModel 30).2 = CSQIT_W1.Foundation.hubbleConstant` | D | — | P+c+Q | 定义重述（无推理）；参数化模型在 30 处与原 def 的字面相等（rfl） | W |
| T0233 | `hubble_not_determined_by_fields` | `theorem hubble_not_determined_by_fields : ¬ ∃ f : CompilerAxiom ℕ ℕ → ℝ, ∀ k : ℕ, f (hubbleModel k).1 = (hubbleModel k).2` | P | no_determiner, hubbleModel(def), inverseFineStructure(def) | P+c+Q | 模型内命题 | OK |
| T0234 | `altBase_e1_eq_19` | `theorem altBase_e1_eq_19 : CSQIT_W1.MinimalCost.WeavingBase.e1 altBase = 19` | S | WeavingBase(def), e1(def), altBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0235 | `altBase_e3_eq_309` | `theorem altBase_e3_eq_309 : CSQIT_W1.MinimalCost.WeavingBase.e3 altBase = 309` | S | WeavingBase(def), e3(def), altBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0236 | `identity_42_fails_on_altBase` | `theorem identity_42_fails_on_altBase : (CSQIT_W1.MinimalCost.WeavingBase.e1 altBase) ^ 2 - CSQIT_W1.MinimalCost.WeavingBase.e3 altBase ≠ 42` | C | altBase_e1_eq_19, altBase_e3_eq_309 | P+c+Q | 数值计算（有限判定） | OK |
| T0237 | `identity_p1p2p4_fails_on_altBase` | `theorem identity_p1p2p4_fails_on_altBase : (CSQIT_W1.MinimalCost.WeavingBase.e1 altBase) ^ 2 - CSQIT_W1.MinimalCost.WeavingBase.e3 altBase ≠ altBase.p1 * altBase.p2 * altBase.p4` | P | altBase_e1_eq_19, altBase_e3_eq_309, altBase(def), p1(def), p2(def), p4(def) | P+c+Q | 模型内命题 | OK |
| T0238 | `div3_rule_gives_280_not_420` | `theorem div3_rule_gives_280_not_420 : paramClosureDiv3 12 60 168 = 280 ∧ paramClosureDiv3 12 60 168 ≠ CSQIT_W1.Foundation.totalClosure` | P | paramClosureDiv3(def), totalClosure_eq_420 | ∅ | 模型内命题 | OK |
| T0239 | `lcm_redundancy_of_12` | `theorem lcm_redundancy_of_12 : Nat.lcm (Nat.lcm 12 60) 168 = Nat.lcm 60 168` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0240 | `omega_sum_fails_on_alt_orders` | `theorem omega_sum_fails_on_alt_orders : altOmegaSum 5460 ≠ 1` | C | altOmegaSum(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0241 | `ClosureSystem.eval_determined` | `theorem ClosureSystem.eval_determined (cs : ClosureSystem) : cs.eval = cs.basis.foldr Nat.lcm 1 / cs.divisor` | D | — | ∅ | 定义重述（无推理）；eval 的定义重述（rfl） | W |
| T0242 | `ClosureSystem.eval_cons` | `theorem ClosureSystem.eval_cons (cs : ClosureSystem) (x : ℕ) : (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval = Nat.lcm x (cs.basis.foldr Nat.lcm 1) / cs.divisor` | D | — | ∅ | 定义重述（无推理）；eval 在 cons 上的定义展开（rfl） | W |
| T0243 | `ClosureSystem.eval_anti_mono_concrete` | `theorem ClosureSystem.eval_anti_mono_concrete : ([12, 60, 168].foldr Nat.lcm 1) / 6 ∣ ([12, 60, 168].foldr Nat.lcm 1) / 2` | C | — | P | 数值计算（有限判定） | OK |
| T0244 | `canonicalClosureSystem_eval_eq_420` | `theorem canonicalClosureSystem_eval_eq_420 : canonicalClosureSystem.eval = 420` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0245 | `drop12_eval_eq_420` | `theorem drop12_eval_eq_420 : (⟨[60, 168], 2, by norm_num⟩ : ClosureSystem).eval = 420` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0246 | `drop60_eval_ne_420` | `theorem drop60_eval_ne_420 : (⟨[12, 168], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0247 | `drop168_eval_ne_420` | `theorem drop168_eval_ne_420 : (⟨[12, 60], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0248 | `canonicalClosure_minimal_basis` | `theorem canonicalClosure_minimal_basis : canonicalClosureSystem.eval = 420 ∧ (⟨[60, 168], 2, by norm_num⟩ : ClosureSystem).eval = 420 ∧ (⟨[12, 168], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420 ∧ (⟨[12, 60], 2, by norm_num⟩ : ClosureSystem).eval ≠ 420` | P | canonicalClosureSystem_eval_eq_420, drop12_eval_eq_420, drop60_eval_ne_420, drop168_eval_ne_420 | P+c+Q | 模型内命题 | OK |
| T0249 | `satisfiesQ_iff_nat_add` | `theorem satisfiesQ_iff_nat_add (a b c d : ℕ) (h : 0 < a * b * d) : SatisfiesQ a b c d ↔ (a + b + c + d) ^ 2 = a * b * c + a * b * d + a * c * d + b * c * d + a * b * d` | P | SatisfiesQ(def) | P+Q | 模型内命题 | OK |
| T0250 | `nat_quad_char` | `theorem nat_quad_char (a b c d : ℕ) : (a + b + c + d) ^ 2 = a * b * c + 2 * (a * b * d) + a * c * d + b * c * d ↔ a * a + (b + c + d) ^ 2 + 2 * (b + c + d) * a = (b * c + 2 * (b * d) + c * d) * a + b * c * d` | P | — | P | 模型内命题 | OK |
| T0251 | `quad_char_int` | `theorem quad_char_int (a b c d : ℤ) : (a + b + c + d) ^ 2 = a*b*c + 2*(a*b*d) + a*c*d + b*c*d ↔ a*a + M4 b c d = K4 b c d * a` | P | M4(def), K4(def) | P+Q | 模型内命题 | OK |
| T0252 | `vieta_partner` | `theorem vieta_partner (a b c d : ℤ) (h : a*a + M4 b c d = K4 b c d * a) : (K4 b c d - a)*(K4 b c d - a) + M4 b c d = K4 b c d * (K4 b c d - a)` | P | M4(def), K4(def) | P+Q | 模型内命题 | OK |
| T0253 | `a_le_abs_K_plus_abs_M` | `theorem a_le_abs_K_plus_abs_M {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : a*a + M4 b c d = K4 b c d * a) : a ≤ \|K4 b c d\| + \|M4 b c d\|` | P | M4(def), K4(def) | P+c+Q | 模型内命题 | OK |
| T0254 | `solsUpTo_12_eq` | `theorem solsUpTo_12_eq : solsUpTo 12 = [(1, 11, 3, 12), (1, 12, 3, 11), (2, 3, 5, 7), (2, 3, 5, 10), (2, 3, 7, 6), (2, 3, 12, 7), (2, 4, 6, 4), (2, 6, 7, 3), (2, 7, 5, 3), (2, 7, 12, 3), (2, 9, 1, 9), (2, 10, 5, 3), (3, 2, 5, 7), (3, 2, 5, 10), (3, 2, 7, 6), (3, 2, 12, 7), (3, 6, 7, 2), (3, 7, 5, 2), (3, 7, 12, 2), (3, 10, 5, 2), (4, 2, 6, 4), (4, 4, 6, 2), (6, 2, 7, 3), (6, 3, 7, 2), (7, 2, 5, 3), (7, 2, 12, 3), (7, 3, 5, 2), (7, 3, 12, 2), (9, 2, 1, 9), (9, 9, 1, 2), (10, 2, 5, 3), (10, 3, 5, 2), (11, 1, 3, 12), (11, 12, 3, 1), (12, 1, 3, 11), (12, 11, 3, 1)]` | C | — | P | 数值计算（有限判定） | OK |
| T0255 | `satisfiesQ_iff_quad` | `theorem satisfiesQ_iff_quad (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : SatisfiesQ a b c d ↔ a * a + (b + c + d) ^ 2 + 2 * (b + c + d) * a = (b * c + 2 * (b * d) + c * d) * a + b * c * d` | P | satisfiesQ_iff_nat_add, nat_quad_char | P+Q | 模型内命题 | OK |
| T0256 | `sat_family_2_3_5_7` | `theorem sat_family_2_3_5_7 : SatisfiesQ 2 3 5 7` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0257 | `sat_family_2_3_5_10` | `theorem sat_family_2_3_5_10 : SatisfiesQ 2 3 5 10` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0258 | `sat_family_2_3_7_6` | `theorem sat_family_2_3_7_6 : SatisfiesQ 2 3 7 6` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0259 | `sat_family_2_3_12_7` | `theorem sat_family_2_3_12_7 : SatisfiesQ 2 3 12 7` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0260 | `sat_family_1_3_11_12` | `theorem sat_family_1_3_11_12 : SatisfiesQ 1 11 3 12` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0261 | `sat_family_2_9_1_9` | `theorem sat_family_2_9_1_9 : SatisfiesQ 2 9 1 9` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0262 | `sat_family_2_4_6_4` | `theorem sat_family_2_4_6_4 : SatisfiesQ 2 4 6 4` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0263 | `sols_outside_range_17_2_7_3` | `theorem sols_outside_range_17_2_7_3 : SatisfiesQ 17 2 7 3` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0264 | `sols_outside_range_60_3_5_7` | `theorem sols_outside_range_60_3_5_7 : SatisfiesQ 60 3 5 7` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0265 | `sols_outside_range_42_2_5_7` | `theorem sols_outside_range_42_2_5_7 : SatisfiesQ 42 2 5 7` | C | SatisfiesQ(def) | P | 数值计算（有限判定） | OK |
| T0266 | `solsAnyUpTo_12_count` | `theorem solsAnyUpTo_12_count : (solsAnyUpTo 12).length = 144` | C | — | P | 数值计算（有限判定） | OK |
| T0267 | `frac_sum_eq_one_iff` | `theorem frac_sum_eq_one_iff (a b c N : ℕ) (hN : 0 < N) : ((a : ℚ) / N + (b : ℚ) / N + (c : ℚ) / N = 1) ↔ N = a + b + c` | P | — | P+c+Q | 模型内命题 | OK |
| T0268 | `altOmegaSum_eq_one_iff` | `theorem altOmegaSum_eq_one_iff (N : ℕ) (hN : 0 < N) : altOmegaSum N = 1 ↔ N = 420` | P | altOmegaSum(def) | P+c+Q | 模型内命题 | OK |
| T0269 | `omega_sum_one_with_N_ne_420` | `theorem omega_sum_one_with_N_ne_420 : ((1 : ℚ) / 3 + 1 / 3 + 1 / 3 = 1) ∧ (3 : ℕ) ≠ 420` | P | — | P+c+Q | 模型内命题 | OK |
| T0270 | `altOmegaSum_420_eq_one` | `theorem altOmegaSum_420_eq_one : altOmegaSum 420 = 1` | C | altOmegaSum(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0271 | `nat_div_div_dvd` | `theorem nat_div_div_dvd (d₁ d₂ L : ℕ) (h₁ : d₁ ∣ d₂) (h₂ : d₂ ∣ L) : L / d₂ ∣ L / d₁` | P | — | P | 模型内命题 | OK |
| T0272 | `nat_div_div_dvd_corollary` | `theorem nat_div_div_dvd_corollary (d₁ d₂ L : ℕ) (h₁ : d₁ ∣ d₂) (h₂ : d₂ ∣ L) (hL : L ≠ 0) : L / d₂ ∣ L / d₁ ∧ L / d₂ ≤ L / d₁` | P | nat_div_div_dvd | P | 模型内命题 | OK |
| T0273 | `ClosureSystem.eval_mono_cons` | `theorem ClosureSystem.eval_mono_cons (cs : ClosureSystem) (x : ℕ) (hx : 0 < x) : cs.eval ≤ (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval` | P | ClosureSystem(def) | P+Q | 模型内命题 | OK |
| T0274 | `ClosureSystem.eval_anti_mono_divisor` | `theorem ClosureSystem.eval_anti_mono_divisor (cs : ClosureSystem) (d : ℕ) (h₁ : cs.divisor ∣ d) (h₂ : d ∣ cs.basis.foldr Nat.lcm 1) (hd : 0 < d) : (⟨cs.basis, d, hd⟩ : ClosureSystem).eval ∣ cs.eval` | P | nat_div_div_dvd | P | 模型内命题 | OK |
| T0275 | `ClosureSystem.eval_anti_mono_divisor_canonical` | `theorem ClosureSystem.eval_anti_mono_divisor_canonical : (⟨[12, 60, 168], 6, by norm_num⟩ : ClosureSystem).eval ∣ canonicalClosureSystem.eval` | P | ClosureSystem(def), canonicalClosureSystem(def) | P+c+Q | 模型内命题 | OK |
| T0276 | `no_sol_22` | `theorem no_sol_22 (c d : ℕ) : ¬ SatisfiesQ 2 2 c d` | P | SatisfiesQ(def), satisfiesQ_iff_nat_add | P+c+Q | 模型内命题 | OK |
| T0277 | `no_sol_232` | `theorem no_sol_232 (d : ℕ) (hd : Nat.Prime d) : ¬ SatisfiesQ 2 3 2 d` | P | satisfiesQ_iff_nat_add | P+c+Q | 模型内命题 | OK |
| T0278 | `no_sol_233` | `theorem no_sol_233 (d : ℕ) (hd : Nat.Prime d) : ¬ SatisfiesQ 2 3 3 d` | P | satisfiesQ_iff_nat_add | P+c+Q | 模型内命题 | OK |
| T0279 | `no_sol_235_small` | `theorem no_sol_235_small (d : ℕ) (hd : Nat.Prime d) (hlt : d < 7) : ¬ SatisfiesQ 2 3 5 d` | P | — | P+c+Q | 模型内命题 | OK |
| T0280 | `prime_solution_lex_min` | `theorem prime_solution_lex_min (a b c d : ℕ) (h : SatisfiesQ a b c d) (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d) : (a, b, c, d) = (2, 3, 5, 7) ∨ 2 < a ∨ (a = 2 ∧ 3 < b) ∨ (a = 2 ∧ b = 3 ∧ 5 < c) ∨ (a = 2 ∧ b = 3 ∧ c = 5 ∧ 7 < d)` | P | no_sol_22, no_sol_232, no_sol_233, no_sol_235_small | P+c+Q | 模型内命题 | OK |
| T0281 | `primeSolsUpTo_12_eq` | `theorem primeSolsUpTo_12_eq : primeSolsUpTo 12 = [(2, 3, 5, 7), (2, 7, 5, 3), (3, 2, 5, 7), (3, 7, 5, 2), (7, 2, 5, 3), (7, 3, 5, 2)]` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0282 | `satisfiesQ_iff_weaving` | `theorem satisfiesQ_iff_weaving (B : CSQIT_W1.MinimalCost.WeavingBase) : CSQIT_W1.MinimalCost.WeavingBase.e1 B ^ 2 - CSQIT_W1.MinimalCost.WeavingBase.e3 B = B.p1 * B.p2 * B.p4 ↔ SatisfiesQ B.p1 B.p2 B.p3 B.p4` | P | p1(def), p2(def), p4(def), satisfiesQ_iff_nat_add, p3(def), WeavingBase(def), e1(def), e3(def) | P+Q | 模型内命题 | OK |
| T0283 | `mkBase_is_min_prime_solution` | `theorem mkBase_is_min_prime_solution : SatisfiesQ 2 3 5 7 ∧ (∀ a b c d : ℕ, SatisfiesQ a b c d → Nat.Prime a → Nat.Prime b → Nat.Prime c → Nat.Prime d → (a, b, c, d) = (2, 3, 5, 7) ∨ 2 < a ∨ (a = 2 ∧ 3 < b) ∨ (a = 2 ∧ b = 3 ∧ 5 < c) ∨ (a = 2 ∧ b = 3 ∧ c = 5 ∧ 7 < d))` | P | sat_family_2_3_5_7, prime_solution_lex_min | P+c+Q | 模型内命题 | OK |
| T0284 | `no_infinite_decomposition` | `theorem no_infinite_decomposition (f : ℕ → ℕ) (hn : 2 ≤ f 0) (hstep : ∀ i, f (i + 1) ∣ f i ∧ 2 ≤ f (i + 1) ∧ f (i + 1) < f i) : False` | P | — | P+Q | 模型内命题 | OK |
| T0285 | `exists_prime_factor_ge2` | `theorem exists_prime_factor_ge2 (n : ℕ) (hn : 2 ≤ n) : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ≤ n` | P | — | P+c+Q | 模型内命题 | OK |
| T0286 | `prime_factorization_unique` | `theorem prime_factorization_unique (n : ℕ) (hn : n ≠ 0) (l : List ℕ) (h₁ : List.prod l = n) (h₂ : ∀ p ∈ l, Nat.Prime p) : List.Perm l n.primeFactorsList` | P | — | P+c+Q | 模型内命题 | OK |
| T0287 | `prime_lt_7` | `theorem prime_lt_7 (p : ℕ) (hp : Nat.Prime p) (hlt : p < 7) : p = 2 ∨ p = 3 ∨ p = 5` | P | — | P+c+Q | 模型内命题 | OK |
| T0288 | `mkBase_slots_are_atoms` | `theorem mkBase_slots_are_atoms : Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0289 | `tower_determined_by_individuals` | `theorem tower_determined_by_individuals (B B' : CSQIT_W1.MinimalCost.WeavingBase) (h1 : B.p1 = B'.p1) (h2 : B.p2 = B'.p2) (h3 : B.p3 = B'.p3) (h4 : B.p4 = B'.p4) : CSQIT_W1.MinimalCost.WeavingBase.e1 B = CSQIT_W1.MinimalCost.WeavingBase.e1 B' ∧ CSQIT_W1.MinimalCost.WeavingBase.e2 B = CSQIT_W1.MinimalCost.WeavingBase.e2 B' ∧ CSQIT_W1.MinimalCost.WeavingBase.e3 B = CSQIT_W1.MinimalCost.WeavingBase.e3 B' ∧ CSQIT_W1.MinimalCost.WeavingBase.e4 B = CSQIT_W1.MinimalCost.WeavingBase.e4 B' ∧ CSQIT_W1.MinimalCost.WeavingBase.A4_order_B B = CSQIT_W1.MinimalCost.WeavingBase.A4_order_B B' ∧ CSQIT_W1.MinimalCost.WeavingBase.A5_order_B B = CSQIT_W1.MinimalCost.WeavingBase.A5_order_B B' ∧ CSQIT_W1.MinimalCost.WeavingBase.PSL27_order_B B = CSQIT_W1.MinimalCost.WeavingBase.PSL27_order_B B' ∧ CSQIT_W1.MinimalCost.WeavingBase.closure_N B = CSQIT_W1.MinimalCost.WeavingBase.closure_N B'` | P | — | P | 模型内命题 | OK |
| T0290 | `closure_tower_accumulates` | `theorem closure_tower_accumulates : 8 < CSQIT_W1.Foundation.closure_sequence_extended 1 ∧ CSQIT_W1.Foundation.closure_sequence_extended 1 < CSQIT_W1.Foundation.totalClosure ∧ CSQIT_W1.Foundation.totalClosure < CSQIT_W1.Foundation.closure_sequence_extended 3` | P | closure_sequence_extended(def), closure_sequence_extended_values, totalClosure_eq_420 | P+c+Q | 模型内命题 | OK |
| T0291 | `hierarchy_picture` | `theorem hierarchy_picture : (∀ f : ℕ → ℕ, 2 ≤ f 0 → (∀ i, f (i + 1) ∣ f i ∧ 2 ≤ f (i + 1) ∧ f (i + 1) < f i) → False) ∧ (∀ n : ℕ, n ≠ 0 → ∀ l : List ℕ, List.prod l = n → (∀ p ∈ l, Nat.Prime p) → List.Perm l n.primeFactorsList) ∧ ¬ ∃ f : CompilerAxiom ℕ ℕ → ℕ, ∀ p : ℕ × ℕ × ℕ, f (closureModel p).1 = (closureModel p).2` | P | no_infinite_decomposition, closure_not_determined_by_fields | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.Main

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0292 | `csqit_w1_final_synthesis` | `theorem csqit_w1_final_synthesis : (∀ α : C, A.input α = []) ∧ ((∀ α β : C, A.output α = A.output β) ∨ ¬ Function.Injective Cx.amplitude) ∧ 0 < inverseAlpha ∧ totalClosure = 420 ∧ Equivalence entangled ∧ omega_b + omega_DM + omega_Lambda = 1` | P | input_must_be_empty, standard_theory_two_aspect_dichotomy, inverseAlpha_pos, totalClosure_eq_420, entangled_is_equivalence, cosmic_sum_eq_one | P+c+Q | 模型内命题 | OK |
| T0293 | `csqit_w1_no_external_constants` | `theorem csqit_w1_no_external_constants : inverseAlpha = (2^7 : ℝ) + (2^3 : ℝ) + 1 + (3^2 : ℝ) / (2 * 5^3 : ℝ)` | P | inverseAlpha_eq_137_036 | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.MinimalCost

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0294 | `e1_mkBase_eq_17` | `theorem e1_mkBase_eq_17 : e1 mkBase = 17` | S | e1(def), mkBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0295 | `e2_mkBase_eq_101` | `theorem e2_mkBase_eq_101 : e2 mkBase = 101` | S | e2(def), mkBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0296 | `e3_mkBase_eq_247` | `theorem e3_mkBase_eq_247 : e3 mkBase = 247` | S | e3(def), mkBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0297 | `e4_mkBase_eq_210` | `theorem e4_mkBase_eq_210 : e4 mkBase = 210` | S | e4(def), mkBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0298 | `closure_N_mkBase_eq_420` | `theorem closure_N_mkBase_eq_420 : closure_N mkBase = 420` | C | closure_N(def), A4_order_B(def), A5_order_B(def), PSL27_order_B(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0299 | `closure_N_is_2_times_e4` | `theorem closure_N_is_2_times_e4 : closure_N mkBase = 2 * e4 mkBase` | C | closure_N_mkBase_eq_420, e4_mkBase_eq_210 | P+c+Q | 数值计算（有限判定） | OK |
| T0300 | `alpha_inv_mkBase_eq_137p036` | `theorem alpha_inv_mkBase_eq_137p036 : alpha_inv mkBase = 137 + 9/250` | C | alpha_inv(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0301 | `alpha_inv_integer_mkBase_eq_137` | `theorem alpha_inv_integer_mkBase_eq_137 : alpha_inv_integer_part mkBase = 137` | C | alpha_inv_integer_part(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0302 | `alpha_inv_fraction_mkBase_eq_9_over_250` | `theorem alpha_inv_fraction_mkBase_eq_9_over_250 : alpha_inv_fraction_part mkBase = 9/250` | C | alpha_inv_fraction_part(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0303 | `alpha_inv_formula_base_in_P` | `theorem alpha_inv_formula_base_in_P : let expr : ℝ` | P | mkBase(def), p1(def), p4(def), p2(def), p3(def), alpha_inv(def) | P+c+Q | 模型内命题 | OK |
| T0304 | `closure_N_mkBase_eq_420'` | `theorem closure_N_mkBase_eq_420' : closure_N mkBase = 420` | P | closure_N_mkBase_eq_420 | P+c+Q | 模型内命题 | OK |
| T0305 | `Omega_Lambda_mkBase_eq_289_over_420` | `theorem Omega_Lambda_mkBase_eq_289_over_420 : Omega_Lambda mkBase = 289 / 420` | P | closure_N(def), mkBase(def), closure_N_mkBase_eq_420', e1(def), e1_mkBase_eq_17, Omega_Lambda(def) | P+c+Q | 模型内命题 | OK |
| T0306 | `Omega_baryon_mkBase_eq_20_over_420` | `theorem Omega_baryon_mkBase_eq_20_over_420 : Omega_baryon mkBase = 20 / 420` | P | closure_N(def), mkBase(def), closure_N_mkBase_eq_420', p1(def), p3(def), Omega_baryon(def) | P+c+Q | 模型内命题 | OK |
| T0307 | `Omega_darkmatter_mkBase_eq_111_over_420` | `theorem Omega_darkmatter_mkBase_eq_111_over_420 : Omega_darkmatter mkBase = 111 / 420` | P | Omega_darkmatter(def), Omega_Lambda_mkBase_eq_289_over_420, Omega_baryon_mkBase_eq_20_over_420 | P+c+Q | 模型内命题 | OK |
| T0308 | `Omega_total_is_one` | `theorem Omega_total_is_one : Omega_Lambda mkBase + Omega_baryon mkBase + Omega_darkmatter mkBase = 1` | P | Omega_darkmatter(def) | P+c+Q | 模型内命题 | OK |
| T0309 | `Weaver_G_mkBase_eq_8` | `theorem Weaver_G_mkBase_eq_8 : Weaver_G mkBase = 8` | S | Weaver_G(def), mkBase(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0310 | `Weaver_Delta_mkBase_eq` | `theorem Weaver_Delta_mkBase_eq : Weaver_Delta mkBase = 8 / (420 * alpha_inv mkBase)` | P | closure_N(def), mkBase(def), closure_N_mkBase_eq_420', Weaver_G(def), Weaver_G_mkBase_eq_8, Weaver_Delta(def) | P+c+Q | 模型内命题 | OK |
| T0311 | `w_DE_mkBase_eq` | `theorem w_DE_mkBase_eq : w_DE mkBase = -1 + 8 / (420 * alpha_inv mkBase)` | S | w_DE(def), Weaver_Delta_mkBase_eq | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0312 | `Weaver_Delta_pos` | `theorem Weaver_Delta_pos : 0 < Weaver_Delta mkBase` | P | alpha_inv(def), mkBase(def), alpha_inv_mkBase_eq_137p036 | P+c+Q | 模型内命题 | OK |
| T0313 | `unification_summary` | `theorem unification_summary : let Ω_Λ` | P | Omega_Lambda(def), mkBase(def), Omega_baryon(def), Omega_darkmatter(def), alpha_inv(def), Weaver_Delta(def), w_DE(def), alpha_inv_mkBase_eq_137p036 | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.ObserverLayering

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0314 | `alpha_level_n_eq_105` | `theorem alpha_level_n_eq_105 : alpha_level_n = 105` | C | alpha_level_n(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0315 | `alpha_level_n_pos` | `theorem alpha_level_n_pos : 0 < alpha_level_n` | C | alpha_level_n_eq_105 | P+c+Q | 数值计算（有限判定） | OK |
| T0316 | `alpha_level_dvd_totalClosure` | `theorem alpha_level_dvd_totalClosure : alpha_level_n ∣ totalClosure` | C | alpha_level_n_eq_105, totalClosure_eq_420 | P+c+Q | 数值计算（有限判定） | OK |
| T0317 | `alpha_level_angle` | `theorem alpha_level_angle : 2 * Real.pi * (alpha_level_n : ℝ) / (totalClosure : ℝ) = Real.pi / 2` | P | alpha_level_n(def), alpha_level_n_eq_105, totalClosure(def), totalClosure_eq_420 | P+c+Q | 模型内命题 | OK |
| T0318 | `cos_at_alpha_level` | `theorem cos_at_alpha_level : Real.cos (2 * Real.pi * (alpha_level_n : ℝ) / (totalClosure : ℝ)) = 0` | S | alpha_level_angle | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0319 | `sin_at_alpha_level` | `theorem sin_at_alpha_level : Real.sin (2 * Real.pi * (alpha_level_n : ℝ) / (totalClosure : ℝ)) = 1` | S | alpha_level_angle | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0320 | `weaver_radial_at_alpha_level` | `theorem weaver_radial_at_alpha_level : (weaver_calibration_vector alpha_level_n alpha_level_n_pos).1 = 1` | C | weaver_calibration_vector(def), cos_at_alpha_level | P+c+Q | 数值计算（有限判定） | OK |
| T0321 | `cp_phase_at_alpha_level` | `theorem cp_phase_at_alpha_level : observed_cp_phase alpha_level_n alpha_level_n_pos = weaver_modulation_amplitude` | C | observed_cp_phase(def), weaver_calibration_vector(def), weaver_modulation_amplitude(def), sin_at_alpha_level | P+c+Q | 数值计算（有限判定） | OK |
| T0322 | `observed_equals_bare_at_alpha_level` | `theorem observed_equals_bare_at_alpha_level : observed_energy alpha_level_n alpha_level_n_pos = curvature_energy alpha_level_n alpha_level_n_pos` | C | observed_energy(def), weaver_radial_at_alpha_level | P+c+Q | 数值计算（有限判定） | OK |
| T0323 | `observerBridge_mkBase_eq_250_over_9` | `theorem observerBridge_mkBase_eq_250_over_9 : observerBridge = 250 / 9` | C | observerBridge(def), p1(def), p2(def), p3(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0324 | `alpha_fraction_is_inv_observerBridge` | `theorem alpha_fraction_is_inv_observerBridge : alpha_inv_fraction_part mkBase = 1 / observerBridge` | P | observerBridge(def), observerBridge_mkBase_eq_250_over_9, alpha_inv_fraction_part(def), mkBase(def), alpha_inv_fraction_mkBase_eq_9_over_250 | P+c+Q | 模型内命题 | OK |
| T0325 | `alpha_inv_absolute_error_bounded` | `theorem alpha_inv_absolute_error_bounded (h_obs : observed_energy alpha_level_n alpha_level_n_pos = 137.035999206) : \|curvature_energy alpha_level_n alpha_level_n_pos - 137.035999206\| < 1e-5` | P | observed_energy(def), alpha_level_n(def), alpha_level_n_pos, curvature_energy(def), observed_equals_bare_at_alpha_level | P+c+Q | 模型内命题 | OK |
| T0326 | `weaver_radial_at_DE_level` | `theorem weaver_radial_at_DE_level : (weaver_calibration_vector totalClosure totalClosure_pos).1 = 1 + weaver_modulation_amplitude` | P | radial_modulation_at_dark_energy_closure | P+c+Q | 模型内命题 | OK |
| T0327 | `observed_energy_at_DE_level` | `theorem observed_energy_at_DE_level : observed_energy totalClosure totalClosure_pos = curvature_energy totalClosure totalClosure_pos * (1 + weaver_modulation_amplitude)` | P | observed_energy_at_dark_energy_closure | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.PhysicalConnect

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0328 | `darkEnergyEOS_eq_explicit` | `theorem darkEnergyEOS_eq_explicit : darkEnergyEOS = -1 + 8 / (420 * 137 : ℝ)` | C | darkEnergyEOS(def), totalClosure_eq_420 | P+c+Q | 数值计算（有限判定） | OK |
| T0329 | `darkEnergyEOS_approx` | `theorem darkEnergyEOS_approx : darkEnergyEOS > -1 ∧ darkEnergyEOS < -0.999` | P | darkEnergyEOS_eq_explicit | P+c+Q | 模型内命题 | OK |
| T0330 | `cosmic_sum_eq_one` | `theorem cosmic_sum_eq_one : omega_b + omega_DM + omega_Lambda = 1` | P | totalClosure(def), totalClosure_eq_420, omega_b(def), omega_DM(def), omega_Lambda(def) | P+c+Q | 模型内命题 | OK |
| T0331 | `omega_values_exact` | `theorem omega_values_exact : omega_b = 1 / 21 ∧ omega_DM = 111 / 420 ∧ omega_Lambda = 289 / 420` | P | totalClosure(def), totalClosure_eq_420, omega_b(def), omega_DM(def), omega_Lambda(def) | P+c+Q | 模型内命题 | OK |
| T0332 | `omega_Lambda_eq_darkEnergyNum_ratio` | `theorem omega_Lambda_eq_darkEnergyNum_ratio : omega_Lambda = (darkEnergyNum : ℝ) / (totalClosure : ℝ)` | P | darkEnergyNum(def), darkEnergyNum_eq_289, omega_Lambda(def) | P+c+Q | 模型内命题 | OK |
| T0333 | `csqit_scaleFactor_eq_frac` | `theorem csqit_scaleFactor_eq_frac (n : ℕ) : csqit_scaleFactor n = (n : ℝ) / ((n : ℝ) + 1)` | C | csqit_scaleFactor(def), projectiveScale(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0334 | `csqit_scaleFactor_strictMono` | `theorem csqit_scaleFactor_strictMono : StrictMono csqit_scaleFactor` | P | csqit_scaleFactor(def), csqit_scaleFactor_eq_frac | P+c+Q | 模型内命题 | OK |
| T0335 | `csqit_w1_unified_summary` | `theorem csqit_w1_unified_summary : 0 < inverseAlpha ∧ 0 < hubbleConstant ∧ 0 < CSQIT_W1.Foundation.PlanckMassDerivation.planckMass 420 ∧ 0 < CSQIT_W1.Foundation.PlanckMassDerivation.gravitationalConstant 420 ∧ totalClosure = 420 ∧ Equivalence entangled ∧ omega_b + omega_DM + omega_Lambda = 1 ∧ darkEnergyEOS > -1 ∧ darkEnergyEOS < -0.999` | P | inverseAlpha_pos, hubbleConstant(def), hubbleConstant_eq, planckMass_pos, gravitationalConstant_pos, totalClosure_eq_420, entangled_is_equivalence, cosmic_sum_eq_one | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.PhysicalPredictions

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0336 | `alpha_inv_rat_value` | `theorem alpha_inv_rat_value : alpha_inv_rat = 137 + 9 / 250` | C | alpha_inv_rat(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0337 | `alpha_inv_rat_numeric` | `theorem alpha_inv_rat_numeric : alpha_inv_rat = 137.036` | C | alpha_inv_rat_value | P+c+Q | 数值计算（有限判定） | OK |
| T0338 | `alpha_inv_value` | `theorem alpha_inv_value : alpha_inv = 137 + 9/250` | C | alpha_inv(def), alpha_inv_rat_value | P+c+Q | 数值计算（有限判定） | OK |
| T0339 | `alpha_inv_error_bound` | `theorem alpha_inv_error_bound : \|alpha_inv - 137.035999\| < 0.001` | P | alpha_inv_value | P+c+Q | 模型内命题 | OK |
| T0340 | `Omega_Lambda_value` | `theorem Omega_Lambda_value : Omega_Lambda = 289 / 420` | C | Omega_Lambda(def), e1_n(def), N_n(def), e4_n(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0341 | `Omega_b_value` | `theorem Omega_b_value : Omega_b = 20 / 420` | C | Omega_b(def), p1_n(def), p3_n(def), N_n(def), e4_n(def), p2_n(def), p4_n(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0342 | `sin2theta_W_candidate_value` | `theorem sin2theta_W_candidate_value : sin2theta_W_candidate = 34 / 147` | C | sin2theta_W_candidate(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def), e1_n(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0343 | `sin2theta_W_candidate_error_bound` | `theorem sin2theta_W_candidate_error_bound : \|(sin2theta_W_candidate : ℝ) - 0.23122\| < 0.0001` | P | sin2theta_W_candidate_value | P+c+Q | 模型内命题 | OK |
| T0344 | `mp_over_me_integer_value` | `theorem mp_over_me_integer_value : mp_over_me_integer = 1836` | C | mp_over_me_integer(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def), e1_n(def) | P | 数值计算（有限判定） | OK |
| T0345 | `mp_over_me_integer_factorization` | `theorem mp_over_me_integer_factorization : mp_over_me_integer = (2 : ℕ)^2 * (3 : ℕ)^3 * 17` | C | mp_over_me_integer_value | P | 数值计算（有限判定） | OK |
| T0346 | `sin2theta_W_forced_by_attractor` | `theorem sin2theta_W_forced_by_attractor : ∀ p₁ p₂ p₃ p₄ : ℕ, p₁ ≥ 2 → p₂ > p₁ → p₃ > p₂ → p₄ > p₃ → alpha_integer_part p₁ p₂ p₄ = 137 → alpha_fraction_eq p₁ p₂ p₃ → sin2theta_W_general p₁ p₂ p₃ p₄ = 34 / 147` | P | attractor_unique, sin2theta_W_general(def) | P+c+Q | 模型内命题 | OK |
| T0347 | `mp_over_me_integer_forced_by_attractor` | `theorem mp_over_me_integer_forced_by_attractor : ∀ p₁ p₂ p₃ p₄ : ℕ, p₁ ≥ 2 → p₂ > p₁ → p₃ > p₂ → p₄ > p₃ → alpha_integer_part p₁ p₂ p₄ = 137 → alpha_fraction_eq p₁ p₂ p₃ → mp_over_me_integer_general p₁ p₂ p₃ p₄ = 1836` | P | attractor_unique, mp_over_me_integer_general(def) | P+c+Q | 模型内命题 | OK |
| T0348 | `neutrinoMassRatioPrediction_eq_33` | `theorem neutrinoMassRatioPrediction_eq_33 : neutrinoMassRatioPrediction = 33` | S | neutrinoMassRatioPrediction(def), spinNetworkExponent_eq_5, closure_sequence_extended_values | P | 化简重述（依赖既有引理） | OK |
| T0349 | `theta13ratioPrediction_eq_16_over_105` | `theorem theta13ratioPrediction_eq_16_over_105 : theta13ratioPrediction = 16 / 105` | C | theta13ratioPrediction(def), closure_sequence_extended_values | P+c+Q | 数值计算（有限判定） | OK |
| T0350 | `theta23ratioPrediction_eq_89_over_105` | `theorem theta23ratioPrediction_eq_89_over_105 : theta23ratioPrediction = 89 / 105` | C | theta23ratioPrediction(def), closure_sequence_extended_values | P+c+Q | 数值计算（有限判定） | OK |
| T0351 | `theta13_plus_theta23_eq_one` | `theorem theta13_plus_theta23_eq_one : theta13ratioPrediction + theta23ratioPrediction = 1` | C | theta13ratioPrediction(def), theta23ratioPrediction(def), closure_sequence_extended_values | P+c+Q | 数值计算（有限判定） | OK |
| T0352 | `theta12ratioPrediction_eq_7_over_12` | `theorem theta12ratioPrediction_eq_7_over_12 : theta12ratioPrediction = 7 / 12` | C | theta12ratioPrediction(def), p3(def), p4(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0353 | `mpMeFractionPrediction_eq_c1_over_c2` | `theorem mpMeFractionPrediction_eq_c1_over_c2 : mpMeFractionPrediction = closure_sequence_extended 1 / closure_sequence_extended 2` | D | — | P+c+Q | 定义重述（无推理）；定义重述（rfl） | W |
| T0354 | `cos2theta_W_candidate_value` | `theorem cos2theta_W_candidate_value : cos2theta_W_candidate = 113 / 147` | C | cos2theta_W_candidate(def), sin2theta_W_candidate_value | P+c+Q | 数值计算（有限判定） | OK |
| T0355 | `cos2theta_W_candidate_error_bound` | `theorem cos2theta_W_candidate_error_bound : \|(cos2theta_W_candidate : ℝ) - 0.76878\| < 0.0002` | P | cos2theta_W_candidate_value | P+c+Q | 模型内命题 | OK |
| T0356 | `cos2theta_W_forced_by_attractor` | `theorem cos2theta_W_forced_by_attractor : ∀ p₁ p₂ p₃ p₄ : ℕ, p₁ ≥ 2 → p₂ > p₁ → p₃ > p₂ → p₄ > p₃ → alpha_integer_part p₁ p₂ p₄ = 137 → alpha_fraction_eq p₁ p₂ p₃ → 1 - sin2theta_W_general p₁ p₂ p₃ p₄ = 113 / 147` | P | attractor_unique, sin2theta_W_general(def) | P+c+Q | 模型内命题 | OK |
| T0357 | `sin2theta_C_candidate_value` | `theorem sin2theta_C_candidate_value : sin2theta_C_candidate = 1 / 20` | C | sin2theta_C_candidate(def), p1_n(def), p3_n(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0358 | `sin2theta_C_candidate_error_bound` | `theorem sin2theta_C_candidate_error_bound : \|(sin2theta_C_candidate : ℝ) - 0.0502\| < 0.001` | P | sin2theta_C_candidate_value | P+c+Q | 模型内命题 | OK |
| T0359 | `lambda_CKM_candidate_pos` | `theorem lambda_CKM_candidate_pos : 0 < lambda_CKM_candidate` | P | p1_n(def), p3_n(def) | P+c+Q | 模型内命题 | OK |
| T0360 | `H0_candidate_rat_value` | `theorem H0_candidate_rat_value : H0_candidate_rat = 203 / 3` | P | H0_candidate_rat(def), e4_n(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def) | P+c+Q | 模型内命题 | OK |
| T0361 | `H0_candidate_numeric` | `theorem H0_candidate_numeric : \|H0_candidate - 67.66\| < 0.01` | C | H0_candidate(def), H0_candidate_rat_value | P+c+Q | 数值计算（有限判定） | OK |
| T0362 | `alpha_s_candidate_rat_value` | `theorem alpha_s_candidate_rat_value : alpha_s_candidate_rat = 27 / 229` | P | alpha_s_candidate_rat(def), e2_n(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def), p1pow7_n(def), p2pow3_n(def) | P+c+Q | 模型内命题 | OK |
| T0363 | `alpha_s_candidate_numeric` | `theorem alpha_s_candidate_numeric : \|alpha_s_candidate - 0.1179\| < 0.002` | C | alpha_s_candidate(def), alpha_s_candidate_rat_value | P+c+Q | 数值计算（有限判定） | OK |
| T0364 | `r_p_candidate_pos` | `theorem r_p_candidate_pos : 0 < r_p_candidate` | P | e4_n(def), p1_n(def), p2_n(def), p3_n(def), p4_n(def), e3_n(def) | P+c+Q | 模型内命题 | OK |
| T0365 | `Omega_DM_candidate_pos` | `theorem Omega_DM_candidate_pos : 0 < Omega_DM_candidate` | P | p2pow3_n(def), p2_n(def), e2_n(def), p4_n(def), p1_n(def), p3_n(def) | P+c+Q | 模型内命题 | OK |
| T0366 | `Sum_m_nu_candidate_rat_value` | `theorem Sum_m_nu_candidate_rat_value : Sum_m_nu_candidate_rat = 1 / 8` | P | Sum_m_nu_candidate_rat(def), c0_n(def), closure_sequence_extended_values, c1_n(def) | P+c+Q | 模型内命题 | OK |
| T0367 | `cos_theta_W_tree_pos` | `theorem cos_theta_W_tree_pos : 0 < cos_theta_W_tree` | P | — | P+c+Q | 模型内命题 | OK |
| T0368 | `mW_over_mZ_candidate_pos` | `theorem mW_over_mZ_candidate_pos : 0 < mW_over_mZ_candidate` | P | cos_theta_W_tree_pos | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.QuantumCorrection

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0369 | `e1_sq_sub_e3_eq_p1p2p4` | `theorem e1_sq_sub_e3_eq_p1p2p4 : (e1 mkBase)^2 - e3 mkBase = mkBase.p1 * mkBase.p2 * mkBase.p4` | P | e1(def), mkBase(def), e1_mkBase_eq_17, e3(def), e3_mkBase_eq_247 | P+c+Q | 模型内命题 | OK |
| T0370 | `e3_from_e1_sq` | `theorem e3_from_e1_sq : e3 mkBase = (e1 mkBase)^2 - mkBase.p1 * mkBase.p2 * mkBase.p4` | P | e1(def), mkBase(def), e3(def), p1(def), p2(def), p4(def), e1_sq_sub_e3_eq_p1p2p4 | P+c+Q | 模型内命题 | OK |
| T0371 | `Omega_Lambda_obs_mol_eq_267` | `theorem Omega_Lambda_obs_mol_eq_267 : Omega_Lambda_obs_mol mkBase = 267` | P | Omega_Lambda_obs_mol(def), e3(def), mkBase(def), e3_mkBase_eq_247 | P+c+Q | 模型内命题 | OK |
| T0372 | `Omega_Lambda_obs_mkBase_eq_267_over_420` | `theorem Omega_Lambda_obs_mkBase_eq_267_over_420 : Omega_Lambda_obs mkBase = 267 / 420` | P | closure_N(def), mkBase(def), closure_N_mkBase_eq_420, Omega_Lambda_obs_mol(def), Omega_Lambda_obs_mol_eq_267, Omega_Lambda_obs(def) | P+c+Q | 模型内命题 | OK |
| T0373 | `Omega_b_obs_mol_eq_21` | `theorem Omega_b_obs_mol_eq_21 : Omega_b_obs_mol mkBase = 21` | C | Omega_b_obs_mol(def), mkBase(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0374 | `Omega_b_obs_mkBase_eq_21_over_420` | `theorem Omega_b_obs_mkBase_eq_21_over_420 : Omega_b_obs mkBase = 21 / 420` | P | closure_N(def), mkBase(def), closure_N_mkBase_eq_420, Omega_b_obs_mol(def), Omega_b_obs_mol_eq_21, Omega_b_obs(def) | P+c+Q | 模型内命题 | OK |
| T0375 | `Omega_DM_obs_mkBase_eq_132_over_420` | `theorem Omega_DM_obs_mkBase_eq_132_over_420 : Omega_DM_obs mkBase = 132 / 420` | P | Omega_DM_obs(def), Omega_Lambda_obs(def), mkBase(def), Omega_Lambda_obs_mkBase_eq_267_over_420, Omega_b_obs(def), Omega_b_obs_mkBase_eq_21_over_420 | P+c+Q | 模型内命题 | OK |
| T0376 | `Omega_sum_obs_eq_one` | `theorem Omega_sum_obs_eq_one : Omega_Lambda_obs mkBase + Omega_b_obs mkBase + Omega_DM_obs mkBase = 1` | C | Omega_DM_obs(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0377 | `obs_molecular_sum_eq_N` | `theorem obs_molecular_sum_eq_N : Omega_Lambda_obs_mol mkBase + Omega_b_obs_mol mkBase + 132 = closure_N mkBase` | P | Omega_Lambda_obs_mol(def), mkBase(def), Omega_Lambda_obs_mol_eq_267, Omega_b_obs_mol(def), Omega_b_obs_mol_eq_21, closure_N(def), closure_N_mkBase_eq_420 | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.QuantumTimeCircle

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0378 | `step_phase_shift_positive` | `theorem step_phase_shift_positive (n : ℕ) : 0 < weave_step_phase_shift n` | P | weave_step_phase_shift(def), projectiveScale(def), projectiveScale_strictMono | P+c+Q | 模型内命题 | OK |
| T0379 | `step_phase_shift_lt_two_pi` | `theorem step_phase_shift_lt_two_pi (n : ℕ) : weave_step_phase_shift n < 2 * Real.pi` | P | weave_step_phase_shift(def), projectiveScale_lt_two_pi, projectiveScale_nonneg | P+c+Q | 模型内命题 | OK |
| T0380 | `time_reversal_conjugates_amplitude` | `theorem time_reversal_conjugates_amplitude (α : ℂ) (hα : α ≠ 0) (h_phase_eq : (amplitude_to_phase α hα).val = Complex.arg α) (h_conj : Complex.arg (star α) = 2 * Real.pi - Complex.arg α) (h_arg_pos : 0 < Complex.arg α) : (time_reversal_on_circle (amplitude_to_phase α hα)).val = Complex.arg (star α)` | P | amplitude_to_phase(def), time_reversal_on_circle(def) | P+c+Q | 模型内命题 | OK |
| T0381 | `berry_phase_residual` | `theorem berry_phase_residual : 2 * Real.pi - berry_phase_around_circle = 2 * Real.pi / 421` | C | berry_phase_around_circle(def) | P+c+Q | 数值计算（有限判定） | OK |

### CSQIT_W1.SequenceStructure

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0382 | `seq_0_eq_2` | `theorem seq_0_eq_2 : seq 0 = 2` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0383 | `seq_1_eq_3` | `theorem seq_1_eq_3 : seq 1 = 3` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0384 | `seq_2_eq_5` | `theorem seq_2_eq_5 : seq 2 = 5` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0385 | `seq_3_eq_7` | `theorem seq_3_eq_7 : seq 3 = 7` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0386 | `seq_4_eq_9` | `theorem seq_4_eq_9 : seq 4 = 9` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0387 | `seq_5_eq_11` | `theorem seq_5_eq_11 : seq 5 = 11` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0388 | `seq_6_eq_13` | `theorem seq_6_eq_13 : seq 6 = 13` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0389 | `seq_7_eq_15` | `theorem seq_7_eq_15 : seq 7 = 15` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0390 | `first_four_terms_eq_base` | `theorem first_four_terms_eq_base : {seq 0, seq 1, seq 2, seq 3} = ({2, 3, 5, 7} : Finset ℕ)` | C | seq_0_eq_2, seq_1_eq_3, seq_2_eq_5, seq_3_eq_7 | P+Q | 数值计算（有限判定） | OK |
| T0391 | `sum_first_four_eq_17` | `theorem sum_first_four_eq_17 : seq 0 + seq 1 + seq 2 + seq 3 = 17` | C | seq_0_eq_2, seq_1_eq_3, seq_2_eq_5, seq_3_eq_7 | ∅ | 数值计算（有限判定） | OK |
| T0392 | `sum_square_eq_289` | `theorem sum_square_eq_289 : (seq 0 + seq 1 + seq 2 + seq 3) ^ 2 = 289` | C | sum_first_four_eq_17 | P | 数值计算（有限判定） | OK |
| T0393 | `product_terms_234_eq_105` | `theorem product_terms_234_eq_105 : seq 1 * seq 2 * seq 3 = 105` | C | seq_1_eq_3, seq_2_eq_5, seq_3_eq_7 | ∅ | 数值计算（有限判定） | OK |
| T0394 | `closure_from_sequence` | `theorem closure_from_sequence : (seq 0) ^ 2 * seq 1 * seq 2 * seq 3 = 420` | C | seq_0_eq_2, seq_1_eq_3, seq_2_eq_5, seq_3_eq_7 | P | 数值计算（有限判定） | OK |
| T0395 | `closure_equals_4_times_105` | `theorem closure_equals_4_times_105 : 420 = (seq 0) ^ 2 * 105` | C | seq_0_eq_2 | P | 数值计算（有限判定） | OK |
| T0396 | `A4_from_sequence` | `theorem A4_from_sequence : (seq 0)^2 * seq 1 = 12` | C | seq_0_eq_2, seq_1_eq_3 | P | 数值计算（有限判定） | OK |
| T0397 | `A5_from_sequence` | `theorem A5_from_sequence : (seq 0)^2 * seq 1 * seq 2 = 60` | C | seq_0_eq_2, seq_1_eq_3, seq_2_eq_5 | P | 数值计算（有限判定） | OK |
| T0398 | `PSL_from_sequence` | `theorem PSL_from_sequence : (seq 0)^3 * seq 1 * seq 3 = 168` | C | seq_0_eq_2, seq_1_eq_3, seq_3_eq_7 | P | 数值计算（有限判定） | OK |
| T0399 | `seq_0_prime` | `theorem seq_0_prime : Nat.Prime (seq 0)` | C | seq_0_eq_2 | P+c+Q | 数值计算（有限判定） | OK |
| T0400 | `seq_1_prime` | `theorem seq_1_prime : Nat.Prime (seq 1)` | C | seq_1_eq_3 | P+c+Q | 数值计算（有限判定） | OK |
| T0401 | `seq_2_prime` | `theorem seq_2_prime : Nat.Prime (seq 2)` | C | seq_2_eq_5 | P+c+Q | 数值计算（有限判定） | OK |
| T0402 | `seq_3_prime` | `theorem seq_3_prime : Nat.Prime (seq 3)` | C | seq_3_eq_7 | P+c+Q | 数值计算（有限判定） | OK |
| T0403 | `seq_4_not_prime` | `theorem seq_4_not_prime : ¬ Nat.Prime (seq 4)` | P | seq_4_eq_9 | P | 模型内命题 | OK |
| T0404 | `first_four_all_prime` | `theorem first_four_all_prime : Nat.Prime (seq 0) ∧ Nat.Prime (seq 1) ∧ Nat.Prime (seq 2) ∧ Nat.Prime (seq 3)` | P | seq_0_prime, seq_1_prime, seq_2_prime, seq_3_prime | P+c+Q | 模型内命题 | OK |
| T0405 | `seq_4_first_composite` | `theorem seq_4_first_composite : ¬ Nat.Prime (seq 4)` | P | seq_4_not_prime | P | 模型内命题 | OK |
| T0406 | `union_of_prime_factors_eq_base` | `theorem union_of_prime_factors_eq_base : A4_prime_factors ∪ A5_prime_factors ∪ PSL_prime_factors = ({2, 3, 5, 7} : Finset ℕ)` | S | A4_prime_factors(def), A5_prime_factors(def), PSL_prime_factors(def) | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0407 | `first_four_eq_union_of_group_factors` | `theorem first_four_eq_union_of_group_factors : {seq 0, seq 1, seq 2, seq 3} = A4_prime_factors ∪ A5_prime_factors ∪ PSL_prime_factors` | P | union_of_prime_factors_eq_base, first_four_terms_eq_base | P+c+Q | 模型内命题 | OK |
| T0408 | `trunc3_misses_PSL` | `theorem trunc3_misses_PSL : ¬ (PSL_prime_factors ⊆ {seq 0, seq 1, seq 2})` | P | PSL_prime_factors(def), seq_0_eq_2, seq_1_eq_3, seq_2_eq_5 | P+Q | 模型内命题 | OK |
| T0409 | `seq_68_eq_137` | `theorem seq_68_eq_137 : seq 68 = 137` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0410 | `nat_prime_137` | `theorem nat_prime_137 : Nat.Prime 137` | C | — | P+c+Q | 数值计算（有限判定） | OK |
| T0411 | `MUST_HAVE_eq_base` | `theorem MUST_HAVE_eq_base : MUST_HAVE = ({2, 3, 5, 7} : Finset ℕ)` | P | union_of_prime_factors_eq_base | P+c+Q | 模型内命题；只是 union_of_prime_factors_eq_base 的别名 | W |
| T0412 | `base_23_excluded` | `theorem base_23_excluded : ¬ (MUST_HAVE ⊆ ({2, 3} : Finset ℕ))` | P | MUST_HAVE_eq_base | P+c+Q | 模型内命题 | OK |
| T0413 | `base_235_excluded` | `theorem base_235_excluded : ¬ (MUST_HAVE ⊆ ({2, 3, 5} : Finset ℕ))` | P | MUST_HAVE_eq_base | P+c+Q | 模型内命题 | OK |
| T0414 | `base_237_excluded` | `theorem base_237_excluded : ¬ (MUST_HAVE ⊆ ({2, 3, 7} : Finset ℕ))` | P | MUST_HAVE_eq_base | P+c+Q | 模型内命题 | OK |
| T0415 | `base_2_excluded` | `theorem base_2_excluded : ¬ (MUST_HAVE ⊆ ({2} : Finset ℕ))` | P | MUST_HAVE_eq_base | P+c+Q | 模型内命题 | OK |
| T0416 | `base_2357_covers` | `theorem base_2357_covers : MUST_HAVE ⊆ ({2, 3, 5, 7} : Finset ℕ)` | S | MUST_HAVE_eq_base | P+c+Q | 化简重述（依赖既有引理） | OK |
| T0417 | `eleven_not_in_MUST_HAVE` | `theorem eleven_not_in_MUST_HAVE : 11 ∉ MUST_HAVE` | C | MUST_HAVE_eq_base | P+c+Q | 数值计算（有限判定） | OK |
| T0418 | `base_235711_has_redundancy` | `theorem base_235711_has_redundancy : ({2, 3, 5, 7} : Finset ℕ) ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) ∧ 11 ∈ ({2, 3, 5, 7, 11} : Finset ℕ) ∧ 11 ∉ MUST_HAVE` | P | eleven_not_in_MUST_HAVE | P+c+Q | 模型内命题 | OK |
| T0419 | `base_uniqueness_by_exclusion` | `theorem base_uniqueness_by_exclusion (B : Finset ℕ) (h1 : MUST_HAVE ⊆ B) (h2 : B ⊆ MUST_HAVE) : B = MUST_HAVE` | P | — | P+c+Q | 弱于名字（前提即结论） | R |
| T0420 | `unique_base_is_2357` | `theorem unique_base_is_2357 (B : Finset ℕ) (h1 : MUST_HAVE ⊆ B) (h2 : B ⊆ MUST_HAVE) : B = ({2, 3, 5, 7} : Finset ℕ)` | P | MUST_HAVE(def), base_uniqueness_by_exclusion, MUST_HAVE_eq_base | P+c+Q | 弱于名字（前提即结论） | R |
| T0421 | `removing_2_breaks_A4` | `theorem removing_2_breaks_A4 : ¬ (A4_prime_factors ⊆ (MUST_HAVE.erase 2))` | P | MUST_HAVE_eq_base, A4_prime_factors(def) | P+c+Q | 模型内命题 | OK |
| T0422 | `removing_3_breaks_all` | `theorem removing_3_breaks_all : ¬ (A4_prime_factors ∪ A5_prime_factors ∪ PSL_prime_factors ⊆ (MUST_HAVE.erase 3))` | P | MUST_HAVE_eq_base, A4_prime_factors(def), A5_prime_factors(def), PSL_prime_factors(def) | P+c+Q | 模型内命题 | OK |
| T0423 | `removing_5_breaks_A5` | `theorem removing_5_breaks_A5 : ¬ (A5_prime_factors ⊆ (MUST_HAVE.erase 5))` | P | MUST_HAVE_eq_base, A5_prime_factors(def) | P+c+Q | 模型内命题 | OK |
| T0424 | `removing_7_breaks_PSL` | `theorem removing_7_breaks_PSL : ¬ (PSL_prime_factors ⊆ (MUST_HAVE.erase 7))` | P | MUST_HAVE_eq_base, PSL_prime_factors(def) | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.TopologicalTime

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0425 | `projective_time_strictMono` | `theorem projective_time_strictMono : StrictMono projective_time` | P | projectiveScale_strictMono | P+c+Q | 模型内命题 | OK |
| T0426 | `projective_time_tends_to_two_pi` | `theorem projective_time_tends_to_two_pi : Tendsto projective_time atTop (nhds (2 * Real.pi))` | P | projective_scale_tendsto_two_pi | P+c+Q | 模型内命题 | OK |
| T0427 | `projective_time_range` | `theorem projective_time_range (n : ℕ) : 0 ≤ projective_time n ∧ projective_time n < 2 * Real.pi` | P | projectiveScale_nonneg, projectiveScale_lt_two_pi | P+c+Q | 模型内命题 | OK |
| T0428 | `time_emergent_holds` | `theorem time_emergent_holds : time_is_emergent_not_fundamental` | D | time_is_emergent_not_fundamental(def) | ∅ | 定义重述（无推理）；等于展开 Prop 定义 time_is_emergent_not_fundamental，无推理 | W |

### CSQIT_W1.TwoAdicStructure

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0429 | `Omega_odd_core_eq_105` | `theorem Omega_odd_core_eq_105 : Omega_odd_core = 105` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0430 | `Omega_odd_core_eq_formula` | `theorem Omega_odd_core_eq_formula : Omega_odd_core = 3 * 5 * 7` | D | — | ∅ | 定义重述（无推理）；Omega_odd_core 的定义重述（rfl） | W |
| T0431 | `A4_odd_part_divides_Omega` | `theorem A4_odd_part_divides_Omega : (A4_order / 4) ∣ Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0432 | `A5_odd_part_divides_Omega` | `theorem A5_odd_part_divides_Omega : (A5_order / 4) ∣ Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0433 | `PSL27_odd_part_divides_Omega` | `theorem PSL27_odd_part_divides_Omega : (PSL27_order / 8) ∣ Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0434 | `all_odd_parts_divide_Omega` | `theorem all_odd_parts_divide_Omega : (A4_order / 4) ∣ Omega_odd_core ∧ (A5_order / 4) ∣ Omega_odd_core ∧ (PSL27_order / 8) ∣ Omega_odd_core` | P | A4_odd_part_divides_Omega, A5_odd_part_divides_Omega, PSL27_odd_part_divides_Omega | P | 模型内命题 | OK |
| T0435 | `lcm_of_three` | `theorem lcm_of_three : Nat.lcm (Nat.lcm A4_order A5_order) PSL27_order = 840` | C | A4_order(def), A5_order(def), PSL27_order(def) | ∅ | 数值计算（有限判定） | OK |
| T0436 | `totalClosure_2adic` | `theorem totalClosure_2adic : totalClosure = 4 * Omega_odd_core` | C | totalClosure_eq_420, Omega_odd_core_eq_105 | ∅ | 数值计算（有限判定） | OK |
| T0437 | `totalClosure_is_lcm_div2` | `theorem totalClosure_is_lcm_div2 : totalClosure = 840 / 2` | C | totalClosure(def), A4_order(def), A5_order(def), PSL27_order(def) | ∅ | 数值计算（有限判定） | OK |
| T0438 | `e4_2adic` | `theorem e4_2adic : (210 : ℕ) = 2 * Omega_odd_core` | C | Omega_odd_core_eq_105 | ∅ | 数值计算（有限判定） | OK |
| T0439 | `totalClosure_eq_2xe4` | `theorem totalClosure_eq_2xe4 : totalClosure = 2 * 210` | C | totalClosure_eq_420 | ∅ | 数值计算（有限判定） | OK |
| T0440 | `closure0_eq_8` | `theorem closure0_eq_8 : closure_sequence_extended 0 = 8` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0441 | `closure0_eq_2_cubed` | `theorem closure0_eq_2_cubed : 8 = 2 ^ 3` | C | — | P | 数值计算（有限判定） | OK |
| T0442 | `closure1_eq_64` | `theorem closure1_eq_64 : closure_sequence_extended 1 = 64` | C | — | ∅ | 数值计算（有限判定） | OK |
| T0443 | `closure1_eq_2_sixth` | `theorem closure1_eq_2_sixth : 64 = 2 ^ 6` | C | — | P | 数值计算（有限判定） | OK |
| T0444 | `closure1_eq_closure0_squared` | `theorem closure1_eq_closure0_squared : closure_sequence_extended 1 = (closure_sequence_extended 0) ^ 2` | C | — | P | 数值计算（有限判定） | OK |
| T0445 | `closure2_decomp` | `theorem closure2_decomp : closure_sequence_extended 2 = 2^2 * Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0446 | `closure3_decomp` | `theorem closure3_decomp : closure_sequence_extended 3 = 2^3 * Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0447 | `closure4_decomp` | `theorem closure4_decomp : closure_sequence_extended 4 = 2^4 * Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0448 | `closure5_decomp` | `theorem closure5_decomp : closure_sequence_extended 5 = 2^5 * Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0449 | `closure6_decomp` | `theorem closure6_decomp : closure_sequence_extended 6 = 2^6 * Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0450 | `closure7_decomp` | `theorem closure7_decomp : closure_sequence_extended 7 = 2^7 * Omega_odd_core` | C | Omega_odd_core_eq_105 | P | 数值计算（有限判定） | OK |
| T0451 | `closure_recurrence` | `theorem closure_recurrence : ∀ n : ℕ, closure_sequence_extended (n + 8) = 2 * closure_sequence_extended (n + 7)` | P | — | ∅ | 模型内命题 | OK |
| T0452 | `why_4_and_8` | `theorem why_4_and_8 : closure_sequence_extended 0 = 2^3 ∧ totalClosure = 2^2 * Omega_odd_core` | P | totalClosure_2adic | P | 模型内命题 | OK |
| T0453 | `global_two_adic_consistency` | `theorem global_two_adic_consistency : Omega_odd_core = 105 ∧ (A4_order / 4) ∣ Omega_odd_core ∧ (A5_order / 4) ∣ Omega_odd_core ∧ (PSL27_order / 8) ∣ Omega_odd_core ∧ Nat.lcm (Nat.lcm A4_order A5_order) PSL27_order = 840 ∧ totalClosure = 840 / 2 ∧ closure_sequence_extended 0 = 2^3 ∧ closure_sequence_extended 1 = 2^6 ∧ closure_sequence_extended 1 = (closure_sequence_extended 0)^2 ∧ closure_sequence_extended 2 = 2^2 * Omega_odd_core ∧ closure_sequence_extended 3 = 2^3 * Omega_odd_core ∧ closure_sequence_extended 4 = 2^4 * Omega_odd_core ∧ closure_sequence_extended 5 = 2^5 * Omega_odd_core ∧ closure_sequence_extended 6 = 2^6 * Omega_odd_core ∧ closure_sequence_extended 7 = 2^7 * Omega_odd_core ∧ closure_sequence_extended 8 = 2 * closure_sequence_extended 7` | P | Omega_odd_core_eq_105, A4_odd_part_divides_Omega, A5_odd_part_divides_Omega, PSL27_odd_part_divides_Omega, lcm_of_three, totalClosure_is_lcm_div2, closure0_eq_2_cubed, closure1_eq_2_sixth | P | 模型内命题 | OK |

### CSQIT_W1.TwoAspect

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0454 | `output_degenerate_theorem` | `theorem output_degenerate_theorem [A : AxiomA M C] (h : left_transitive (M` | P | — | ∅ | 模型内命题 | OK |
| T0455 | `amplitude_injective_implies_left_mul_injective` | `theorem amplitude_injective_implies_left_mul_injective [A : AxiomA M C] [Cx : AxiomC M C] (h_inj : Function.Injective Cx.amplitude) (β : C) : Function.Injective (fun (α : C) => A.compose α β)` | P | — | P+c+Q | 模型内命题 | OK |
| T0456 | `amplitude_injective_implies_left_transitive` | `theorem amplitude_injective_implies_left_transitive [A : AxiomA M C] [Cx : AxiomC M C] [Finite C] [DecidableEq C] (h_inj : Function.Injective Cx.amplitude) : left_transitive (M` | P | amplitude_injective_implies_left_mul_injective | P+c+Q | 模型内命题 | OK |
| T0457 | `standard_theory_two_aspect_dichotomy` | `theorem standard_theory_two_aspect_dichotomy [A : AxiomA M C] [Cx : AxiomC M C] [Finite C] [DecidableEq C] : (∀ (α β : C), A.output α = A.output β) ∨ ¬ Function.Injective Cx.amplitude` | P | left_transitive(def), amplitude_injective_implies_left_transitive, output_degenerate_theorem | P+c+Q | 模型内命题 | OK |
| T0458 | `standard_theory_no_two_aspect_balance` | `theorem standard_theory_no_two_aspect_balance [A : AxiomA M C] [Cx : AxiomC M C] [Finite C] [DecidableEq C] (h_output_nontrivial : ∃ (α β : C), A.output α ≠ A.output β) : ¬ Function.Injective Cx.amplitude` | P | standard_theory_two_aspect_dichotomy | P+c+Q | 模型内命题 | OK |
| T0459 | `two_aspect_summary` | `theorem two_aspect_summary [A : AxiomA M C] [Cx : AxiomC M C] [Finite C] [DecidableEq C] : ((∃ α β : C, A.output α ≠ A.output β) → ¬ Function.Injective Cx.amplitude) ∧ ((Function.Injective Cx.amplitude) → (∀ α β : C, A.output α = A.output β))` | P | standard_theory_no_two_aspect_balance, amplitude_injective_implies_left_transitive, output_degenerate_theorem | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.TwoAspectNoFinite

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0460 | `amplitude_injective_implies_compose_comm` | `theorem amplitude_injective_implies_compose_comm [A : AxiomA M C] [Cx : AxiomC M C] (h_inj : Function.Injective Cx.amplitude) (α β : C) : A.compose α β = A.compose β α` | P | — | P+c+Q | 模型内命题 | OK |
| T0461 | `compose_comm_implies_output_const` | `theorem compose_comm_implies_output_const [A : AxiomA M C] (h_comm : ∀ γ β : C, A.compose γ β = A.compose β γ) : ∀ (γ β : C), A.output γ = A.output β` | P | — | ∅ | 模型内命题 | OK |
| T0462 | `two_aspect_dichotomy_no_finite` | `theorem two_aspect_dichotomy_no_finite [A : AxiomA M C] [Cx : AxiomC M C] : (∀ (α β : C), A.output α = A.output β) ∨ ¬ Function.Injective Cx.amplitude` | P | amplitude_injective_implies_compose_comm, compose_comm_implies_output_const | P+c+Q | 模型内命题 | OK |
| T0463 | `no_two_aspect_balance_no_finite` | `theorem no_two_aspect_balance_no_finite [A : AxiomA M C] [Cx : AxiomC M C] (h_output_nontrivial : ∃ (α β : C), A.output α ≠ A.output β) : ¬ Function.Injective Cx.amplitude` | P | two_aspect_dichotomy_no_finite | P+c+Q | 模型内命题 | OK |

### CSQIT_W1.WeaverPopulation

| # | 定理名 | Lean 原句（源码抽取） | 级 | 依赖 | 公理 | 强度 | 风险 |
|---|---|---|---|---|---|---|---|
| T0464 | `alpha_inv_pos` | `theorem alpha_inv_pos : (0 : ℝ) < alpha_inv_exact` | C | alpha_inv_exact(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0465 | `closure_pos` | `theorem closure_pos : (0 : ℝ) < closure_exact` | C | closure_exact(def) | P+c+Q | 数值计算（有限判定） | OK |
| T0466 | `denominator_pos` | `theorem denominator_pos : (0 : ℝ) < closure_exact * alpha_inv_exact` | P | closure_pos, alpha_inv_pos | P+c+Q | 模型内命题 | OK |
| T0467 | `alpha_inv_exact_eq_inverseFineStructure` | `theorem alpha_inv_exact_eq_inverseFineStructure : alpha_inv_exact = CSQIT_W1.Foundation.inverseFineStructure` | D | — | P+c+Q | 定义重述（无推理）；两定义体逐字相同的桥接（rfl） | W |
| T0468 | `closure_exact_eq_totalClosure` | `theorem closure_exact_eq_totalClosure : closure_exact = (CSQIT_W1.Foundation.totalClosure : ℝ)` | C | closure_exact(def), totalClosure_eq_420 | P+c+Q | 数值计算（有限判定） | OK |
| T0469 | `w_DE_at_1_formula` | `theorem w_DE_at_1_formula : w_DE 1 = -1 + 1 / (closure_exact * alpha_inv_exact)` | D | — | P+c+Q | 定义重述（无推理）；w_DE 定义在 n=1 的展开（rfl） | W |
| T0470 | `w_DE_at_8_formula` | `theorem w_DE_at_8_formula : w_DE 8 = -1 + 8 / (closure_exact * alpha_inv_exact)` | D | — | P+c+Q | 定义重述（无推理）；w_DE 定义在 n=8 的展开（rfl） | W |
| T0471 | `weaver_maintenance_cost_strictly_pos` | `theorem weaver_maintenance_cost_strictly_pos (N : ℝ) (hN_pos : 0 < N) : 0 < weaver_maintenance_cost N` | P | weaver_maintenance_cost(def), denominator_pos | P+c+Q | 模型内命题 | OK |
| T0472 | `w_DE_always_gt_neg_one` | `theorem w_DE_always_gt_neg_one (N : ℝ) (hN_pos : 0 < N) : w_DE N > -1` | P | weaver_maintenance_cost(def), weaver_maintenance_cost_strictly_pos, w_DE(def) | P+c+Q | 模型内命题 | OK |
| T0473 | `w_DE_strictly_increasing` | `theorem w_DE_strictly_increasing (N1 N2 : ℝ) (hN1_pos : 0 < N1) (hN12 : N1 < N2) : w_DE N1 < w_DE N2` | P | weaver_maintenance_cost(def), closure_exact(def), alpha_inv_exact(def), denominator_pos, w_DE(def) | P+c+Q | 模型内命题 | OK |
| T0474 | `w_DE_tendsto_neg_one_at_zero` | `theorem w_DE_tendsto_neg_one_at_zero : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ N : ℝ, 0 < N → N < δ → \|w_DE N + 1\| < ε` | P | closure_exact(def), alpha_inv_exact(def), denominator_pos, weaver_maintenance_cost(def), weaver_maintenance_cost_strictly_pos, w_DE(def) | P+c+Q | 模型内命题 | OK |

## 3. 纯定义展开清单（D 级，共 28 条）

这些“定理”实际是定义记号的重述（`rfl`/`unfold`），不构成推理。
按名字强弱再分：名字含强断言词者列 W。

| # | 定理名 | 原句 | 类别 |
|---|---|---|---|
| D01 | `consensus_rate_eq_speedOfLight` | `theorem consensus_rate_eq_speedOfLight (n : ℕ) : consensus_propagation_rate n = speedOfLight n` | OK |
| D02 | `axion_mass_prediction_value` | `theorem axion_mass_prediction_value : axion_mass_prediction = 1.03e-9` | OK |
| D03 | `weaver_phase_is_pi` | `theorem weaver_phase_is_pi : weaver_phase_on_circle = Real.pi` | OK |
| D04 | `declaration_p1_eq_2` | `theorem declaration_p1_eq_2 : mkBase.p1 = 2` | OK |
| D05 | `declaration_p2_eq_3` | `theorem declaration_p2_eq_3 : mkBase.p2 = 3` | OK |
| D06 | `declaration_p3_eq_5` | `theorem declaration_p3_eq_5 : mkBase.p3 = 5` | OK |
| D07 | `declaration_p4_eq_7` | `theorem declaration_p4_eq_7 : mkBase.p4 = 7` | OK |
| D08 | `hubbleConstant_eq` | `theorem hubbleConstant_eq : hubbleConstant = (137 + 9 / 250) * 30 / 61` | OK |
| D09 | `speedOfLight_current_eq` | `theorem speedOfLight_current_eq : speedOfLight_current = 2 * Real.pi / (((totalClosure : ℝ) + 1) ^ 2)` | OK |
| D10 | `period2_eq_8` | `theorem period2_eq_8 : period2_element_count = 8` | OK |
| D11 | `period3_eq_8` | `theorem period3_eq_8 : period3_element_count = 8` | OK |
| D12 | `shell_n2_eq_8` | `theorem shell_n2_eq_8 : electron_shell_n2_orbitals = 8` | OK |
| D13 | `total_periods_eq_7` | `theorem total_periods_eq_7 : total_periods = 7` | OK |
| D14 | `spinNetworkExponent_eq_5` | `theorem spinNetworkExponent_eq_5 : spinNetworkExponent = 5` | OK |
| D15 | `weavingStiffnessBase_factorization` | `theorem weavingStiffnessBase_factorization : weavingStiffnessBase = inverseAlpha * observerBridge * (totalClosure : ℝ) / 289` | W |
| D16 | `timeCircleCircumference_from_topology` | `theorem timeCircleCircumference_from_topology : timeCircleCircumference = 2 * Real.pi` | OK |
| D17 | `planckMass_full_expansion` | `theorem planckMass_full_expansion (n : ℕ) : planckMass n = (inverseAlpha * observerBridge * (totalClosure : ℝ) / 289) * Real.sqrt (timeCircleCircumference * (totalClosure : ℝ) ^ spinNetworkExponent) / ((n : ℝ) + 1)` | OK |
| D18 | `hurwitz_orders_eq_base_subset` | `theorem hurwitz_orders_eq_base_subset : hurwitzOrders = [mkBase.p1, mkBase.p2, mkBase.p4]` | W |
| D19 | `dark_energy_eq_S_sq` | `theorem dark_energy_eq_S_sq : darkEnergyNumerator = S ^ 2` | OK |
| D20 | `hubbleModel_30_eq_hubbleConstant` | `theorem hubbleModel_30_eq_hubbleConstant : (hubbleModel 30).2 = CSQIT_W1.Foundation.hubbleConstant` | OK |
| D21 | `ClosureSystem.eval_determined` | `theorem ClosureSystem.eval_determined (cs : ClosureSystem) : cs.eval = cs.basis.foldr Nat.lcm 1 / cs.divisor` | W |
| D22 | `ClosureSystem.eval_cons` | `theorem ClosureSystem.eval_cons (cs : ClosureSystem) (x : ℕ) : (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval = Nat.lcm x (cs.basis.foldr Nat.lcm 1) / cs.divisor` | OK |
| D23 | `mpMeFractionPrediction_eq_c1_over_c2` | `theorem mpMeFractionPrediction_eq_c1_over_c2 : mpMeFractionPrediction = closure_sequence_extended 1 / closure_sequence_extended 2` | OK |
| D24 | `time_emergent_holds` | `theorem time_emergent_holds : time_is_emergent_not_fundamental` | OK |
| D25 | `Omega_odd_core_eq_formula` | `theorem Omega_odd_core_eq_formula : Omega_odd_core = 3 * 5 * 7` | OK |
| D26 | `alpha_inv_exact_eq_inverseFineStructure` | `theorem alpha_inv_exact_eq_inverseFineStructure : alpha_inv_exact = CSQIT_W1.Foundation.inverseFineStructure` | W |
| D27 | `w_DE_at_1_formula` | `theorem w_DE_at_1_formula : w_DE 1 = -1 + 1 / (closure_exact * alpha_inv_exact)` | OK |
| D28 | `w_DE_at_8_formula` | `theorem w_DE_at_8_formula : w_DE 8 = -1 + 8 / (closure_exact * alpha_inv_exact)` | OK |

## 4. 陈述弱于名字清单

### 4.1 R 级问题（前提即结论，或陈述与名字不符）

| 定理名 | Lean 原句 | 问题 |
|---|---|---|
| `weaver_mass_scale_conditional` | `theorem weaver_mass_scale_conditional (h_64 : mass_scale_at_closure 64 (by norm_num) = 246.22) : mass_scale_at_closure 64 (by norm_num) = 246.22` | 前提 h_64 与结论逐字相同（(h : P) ⊢ P），零信息；名字像物理预言 |
| `time_reversal_symmetry_conditional` | `theorem time_reversal_symmetry_conditional (n : ℕ) (hn : 0 < n) (hn_840 : n < 840) (h_sym : curvature_energy (840 - n) (by omega) = curvature_energy n hn) : curvature_energy (840 - n) (by omega) = curvature_energy n hn` | 前提 h_sym 与结论逐字相同，零信息；名字像对称性定理 |
| `strong_cp_naturalness_theorem` | `theorem strong_cp_naturalness_theorem (h_numeric : observed_cp_phase 8 (by norm_num) = 2.1e-5) : observed_cp_phase 8 (by norm_num) = 2.1e-5` | 前提 h_numeric 与结论逐字相同，零信息；docstring 宣称“从第一原理解决强 CP 问题” |
| `weak_parity_violation_theorem` | `theorem weak_parity_violation_theorem (h_numeric : observed_cp_phase 64 (by norm_num) = 1.13e-4) : observed_cp_phase 64 (by norm_num) = 1.13e-4` | 前提 h_numeric 与结论逐字相同，零信息；名字像宇称破坏定理 |
| `axion_mass_topological_solution` | `theorem axion_mass_topological_solution (m_a : ℝ) (h_field_eq : m_a^2 = (Λ_QCD_topological^4 / axion_decay_constant^2) * (8 / totalClosure) * (1 / 137)) : m_a^2 = (Λ_QCD_topological^4 / axion_decay_constant^2) * (8 / totalClosure) * (1 / 137)` | 前提 h_field_eq 与结论逐字相同，零信息；名字像“解” |
| `curvature_jump_at_8_conditional` | `theorem curvature_jump_at_8_conditional (h_jump : curvature_jump 8 = weavingStiffnessBase * (2 * Real.pi / 7) ^ 2 / (8 * inverseAlpha)) : curvature_jump 8 = weavingStiffnessBase * (2 * Real.pi / 7) ^ 2 / (8 * inverseAlpha)` | 前提 h_jump 与结论逐字相同，零信息 |
| `curvature_jump_at_420_conditional` | `theorem curvature_jump_at_420_conditional (h_omega : ℝ) (h_proportional : curvature_jump 420 = h_omega * weavingStiffnessBase) : curvature_jump 420 = h_omega * weavingStiffnessBase` | 前提 h_proportional 与结论逐字相同，零信息 |
| `base_uniqueness_by_exclusion` | `theorem base_uniqueness_by_exclusion (B : Finset ℕ) (h1 : MUST_HAVE ⊆ B) (h2 : B ⊆ MUST_HAVE) : B = MUST_HAVE` | 证明仅为集合外延性（Finset.Subset.antisymm）：B⊇M ∧ B⊆M ⊢ B=M；不证明任何基底唯一性 |
| `unique_base_is_2357` | `theorem unique_base_is_2357 (B : Finset ℕ) (h1 : MUST_HAVE ⊆ B) (h2 : B ⊆ MUST_HAVE) : B = ({2, 3, 5, 7} : Finset ℕ)` | 同 base_uniqueness_by_exclusion，只把 MUST_HAVE 换成字面量；论文以它宣称“唯一素基底”（paper_revision .tex:486-492, 524-526），陈述强度不匹配 |

### 4.2 定义重述但名字像实质结论（W 级 + 人工补充）

| 定理名 | 原句 | 说明 |
|---|---|---|
| `consensus_rate_eq_speedOfLight` | `theorem consensus_rate_eq_speedOfLight (n : ℕ) : consensus_propagation_rate n = speedOfLight n` | 同义定义的重述（rfl） |
| `axion_mass_prediction_value` | `theorem axion_mass_prediction_value : axion_mass_prediction = 1.03e-9` | 定义 axion_mass_prediction 的字面重述（rfl），“prediction”无推导 |
| `weaver_phase_is_pi` | `theorem weaver_phase_is_pi : weaver_phase_on_circle = Real.pi` | 定义 weaver_phase_on_circle 的字面重述（rfl） |
| `core_collapse_independent_of_output` | `theorem core_collapse_independent_of_output [CA : CompilerAxiom M C] : ∀ (α : C), CA.input α = []` | 只是 core_collapse 的别名（exact），未证明“与 output 无关”的任何新内容 |
| `compiler_theorem_summary` | `theorem compiler_theorem_summary [CA : CompilerAxiom M C] : (∀ α : C, CA.input α = []) ∧ (∀ α x, ¬ (x ∈ CA.input α)) ∧ (∀ α β γ, CA.compose (CA.compose α β) γ = CA.compose α (CA.compose β γ))` | core_collapse + no_dependency + CA.assoc 的打包，未新增内容 |
| `declaration_p1_eq_2` | `theorem declaration_p1_eq_2 : mkBase.p1 = 2` | mkBase.p1 的定义重述（rfl） |
| `declaration_p2_eq_3` | `theorem declaration_p2_eq_3 : mkBase.p2 = 3` | mkBase.p2 的定义重述（rfl） |
| `declaration_p3_eq_5` | `theorem declaration_p3_eq_5 : mkBase.p3 = 5` | mkBase.p3 的定义重述（rfl） |
| `declaration_p4_eq_7` | `theorem declaration_p4_eq_7 : mkBase.p4 = 7` | mkBase.p4 的定义重述（rfl） |
| `period2_eq_8` | `theorem period2_eq_8 : period2_element_count = 8` | period2_element_count 的定义重述（rfl） |
| `period3_eq_8` | `theorem period3_eq_8 : period3_element_count = 8` | period3_element_count 的定义重述（rfl） |
| `shell_n2_eq_8` | `theorem shell_n2_eq_8 : electron_shell_n2_orbitals = 8` | electron_shell_n2_orbitals 的定义重述（rfl） |
| `total_periods_eq_7` | `theorem total_periods_eq_7 : total_periods = 7` | total_periods 的定义重述（rfl） |
| `spinNetworkExponent_eq_5` | `theorem spinNetworkExponent_eq_5 : spinNetworkExponent = 5` | spinNetworkExponent 的定义重述（rfl） |
| `timeCircleCircumference_from_topology` | `theorem timeCircleCircumference_from_topology : timeCircleCircumference = 2 * Real.pi` | timeCircleCircumference 的定义重述（rfl） |
| `hurwitz_orders_eq_base_subset` | `theorem hurwitz_orders_eq_base_subset : hurwitzOrders = [mkBase.p1, mkBase.p2, mkBase.p4]` | 自定义列表与基底字段的字面相等（rfl） |
| `dark_energy_eq_S_sq` | `theorem dark_energy_eq_S_sq : darkEnergyNumerator = S ^ 2` | darkEnergyNumerator 的定义重述（rfl） |
| `forty_two_unique_of_base` | `theorem forty_two_unique_of_base (B : WeavingBase) (h₁ : B.p1 = 2) (h₂ : B.p2 = 3) (h₃ : B.p3 = 5) (h₄ : B.p4 = 7) : (e1 B) ^ 2 - e3 B = 42` | 名字含 unique，但陈述是“给定基底= (2,3,5,7) 后 42 被强制”；唯一性指给定输入后的值唯一，不是基底唯一 |
| `hubbleModel_30_eq_hubbleConstant` | `theorem hubbleModel_30_eq_hubbleConstant : (hubbleModel 30).2 = CSQIT_W1.Foundation.hubbleConstant` | 参数化模型在 30 处与原 def 的字面相等（rfl） |
| `ClosureSystem.eval_determined` | `theorem ClosureSystem.eval_determined (cs : ClosureSystem) : cs.eval = cs.basis.foldr Nat.lcm 1 / cs.divisor` | eval 的定义重述（rfl） |
| `ClosureSystem.eval_cons` | `theorem ClosureSystem.eval_cons (cs : ClosureSystem) (x : ℕ) : (⟨x :: cs.basis, cs.divisor, cs.divisor_pos⟩ : ClosureSystem).eval = Nat.lcm x (cs.basis.foldr Nat.lcm 1) / cs.divisor` | eval 在 cons 上的定义展开（rfl） |
| `mpMeFractionPrediction_eq_c1_over_c2` | `theorem mpMeFractionPrediction_eq_c1_over_c2 : mpMeFractionPrediction = closure_sequence_extended 1 / closure_sequence_extended 2` | 定义重述（rfl） |
| `MUST_HAVE_eq_base` | `theorem MUST_HAVE_eq_base : MUST_HAVE = ({2, 3, 5, 7} : Finset ℕ)` | 只是 union_of_prime_factors_eq_base 的别名 |
| `time_emergent_holds` | `theorem time_emergent_holds : time_is_emergent_not_fundamental` | 等于展开 Prop 定义 time_is_emergent_not_fundamental，无推理 |
| `Omega_odd_core_eq_formula` | `theorem Omega_odd_core_eq_formula : Omega_odd_core = 3 * 5 * 7` | Omega_odd_core 的定义重述（rfl） |
| `alpha_inv_exact_eq_inverseFineStructure` | `theorem alpha_inv_exact_eq_inverseFineStructure : alpha_inv_exact = CSQIT_W1.Foundation.inverseFineStructure` | 两定义体逐字相同的桥接（rfl） |
| `w_DE_at_1_formula` | `theorem w_DE_at_1_formula : w_DE 1 = -1 + 1 / (closure_exact * alpha_inv_exact)` | w_DE 定义在 n=1 的展开（rfl） |
| `w_DE_at_8_formula` | `theorem w_DE_at_8_formula : w_DE 8 = -1 + 8 / (closure_exact * alpha_inv_exact)` | w_DE 定义在 n=8 的展开（rfl） |

### 4.3 名字含强断言词的 D 级定理（抽取规则标记 W）

| 定理名 | 原句 |
|---|---|
| `weavingStiffnessBase_factorization` | `theorem weavingStiffnessBase_factorization : weavingStiffnessBase = inverseAlpha * observerBridge * (totalClosure : ℝ) / 289` |
| `hurwitz_orders_eq_base_subset` | `theorem hurwitz_orders_eq_base_subset : hurwitzOrders = [mkBase.p1, mkBase.p2, mkBase.p4]` |
| `ClosureSystem.eval_determined` | `theorem ClosureSystem.eval_determined (cs : ClosureSystem) : cs.eval = cs.basis.foldr Nat.lcm 1 / cs.divisor` |
| `alpha_inv_exact_eq_inverseFineStructure` | `theorem alpha_inv_exact_eq_inverseFineStructure : alpha_inv_exact = CSQIT_W1.Foundation.inverseFineStructure` |

## 5. R 级清单（实质问题，待确认修订；本轮未改代码）

**R1. `weaver_mass_scale_conditional`** — 前提 h_64 与结论逐字相同（(h : P) ⊢ P），零信息；名字像物理预言

- 位置：`CSQIT_W1.AlgebraicTimeCircle`
- 原句：`theorem weaver_mass_scale_conditional (h_64 : mass_scale_at_closure 64 (by norm_num) = 246.22) : mass_scale_at_closure 64 (by norm_num) = 246.22`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R2. `time_reversal_symmetry_conditional`** — 前提 h_sym 与结论逐字相同，零信息；名字像对称性定理

- 位置：`CSQIT_W1.AlgebraicTimeCircle`
- 原句：`theorem time_reversal_symmetry_conditional (n : ℕ) (hn : 0 < n) (hn_840 : n < 840) (h_sym : curvature_energy (840 - n) (by omega) = curvature_energy n hn) : curvature_energy (840 - n) (by omega) = curvature_energy n hn`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R3. `strong_cp_naturalness_theorem`** — 前提 h_numeric 与结论逐字相同，零信息；docstring 宣称“从第一原理解决强 CP 问题”

- 位置：`CSQIT_W1.AlgebraicTimeCircle`
- 原句：`theorem strong_cp_naturalness_theorem (h_numeric : observed_cp_phase 8 (by norm_num) = 2.1e-5) : observed_cp_phase 8 (by norm_num) = 2.1e-5`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R4. `weak_parity_violation_theorem`** — 前提 h_numeric 与结论逐字相同，零信息；名字像宇称破坏定理

- 位置：`CSQIT_W1.AlgebraicTimeCircle`
- 原句：`theorem weak_parity_violation_theorem (h_numeric : observed_cp_phase 64 (by norm_num) = 1.13e-4) : observed_cp_phase 64 (by norm_num) = 1.13e-4`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R5. `curvature_jump_at_8_conditional`** — 前提 h_jump 与结论逐字相同，零信息

- 位置：`CSQIT_W1.GravitationalAnomaly`
- 原句：`theorem curvature_jump_at_8_conditional (h_jump : curvature_jump 8 = weavingStiffnessBase * (2 * Real.pi / 7) ^ 2 / (8 * inverseAlpha)) : curvature_jump 8 = weavingStiffnessBase * (2 * Real.pi / 7) ^ 2 / (8 * inverseAlpha)`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R6. `curvature_jump_at_420_conditional`** — 前提 h_proportional 与结论逐字相同，零信息

- 位置：`CSQIT_W1.GravitationalAnomaly`
- 原句：`theorem curvature_jump_at_420_conditional (h_omega : ℝ) (h_proportional : curvature_jump 420 = h_omega * weavingStiffnessBase) : curvature_jump 420 = h_omega * weavingStiffnessBase`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R7. `axion_mass_topological_solution`** — 前提 h_field_eq 与结论逐字相同，零信息；名字像“解”

- 位置：`CSQIT_W1.AxionDarkEnergy`
- 原句：`theorem axion_mass_topological_solution (m_a : ℝ) (h_field_eq : m_a^2 = (Λ_QCD_topological^4 / axion_decay_constant^2) * (8 / totalClosure) * (1 / 137)) : m_a^2 = (Λ_QCD_topological^4 / axion_decay_constant^2) * (8 / totalClosure) * (1 / 137)`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R8. `base_uniqueness_by_exclusion`** — 证明仅为集合外延性（Finset.Subset.antisymm）：B⊇M ∧ B⊆M ⊢ B=M；不证明任何基底唯一性

- 位置：`CSQIT_W1.SequenceStructure`
- 原句：`theorem base_uniqueness_by_exclusion (B : Finset ℕ) (h1 : MUST_HAVE ⊆ B) (h2 : B ⊆ MUST_HAVE) : B = MUST_HAVE`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

**R9. `unique_base_is_2357`** — 同 base_uniqueness_by_exclusion，只把 MUST_HAVE 换成字面量；论文以它宣称“唯一素基底”（paper_revision .tex:486-492, 524-526），陈述强度不匹配

- 位置：`CSQIT_W1.SequenceStructure`
- 原句：`theorem unique_base_is_2357 (B : Finset ℕ) (h1 : MUST_HAVE ⊆ B) (h2 : B ⊆ MUST_HAVE) : B = ({2, 3, 5, 7} : Finset ℕ)`
- 证明：一行，仅调用一条既有引理（详见 §2 该行）
- 建议：删除，或改名为 `*_vacuous` / 明确标注“不承载信息”；
  若保留，docstring 不得宣称物理结论。**需用户确认后才改。**

## 6. 统计结论

- 定理总数：474
- 纯定义展开（D）：28（5.9%）
- 空条件（前提即结论，R）：9（1.9%）
- 其余（C/S/P）：437（92.2%）

**“真正由证明获得的内容”两种口径**（必须同时给出，避免用口径夸大）：

| 口径 | 公式 | 结果 | 含义 |
|---|---|---|---|
| 宽口径（排除定义重述与空条件） | (总数−D−R)/总数 | 92.2% | 把有界计算 C 与化简 S 也算作内容 |
| 严格口径（只算多步推理 P） | P/总数 | 46.0% | 只有真正需要 have/cases/induction/linarith 等的证明 |
| 最严格（P 且非空条件） | (P−R)/总数 | 44.1% | 排除了上面登记的空条件（R 均属 P 级） |

分解：`D {d}` + `C {c}` + `S {s}` + `P {p}` = {total}（R 已计入 P，未重复扣）。

**一句话结论**：全库 474 条 theorem/lemma 中，真正需要多步推理的只有 218 条（46.0%）；其中 9 条是前提即结论的空条件（R）。**按严格口径，真正由证明获得的独立内容约占四成半**；其余主要是定义展开、有限数值计算与化简重述。
