# DETERMINACY · 决定性图谱（第三轮任务 B，2026-11-04）

每一行给出且仅给出三档之一；每档配一条 Lean 定理（全部编译通过，
零新增 axiom、零 sorry）。判定依据只有四档：已证 / 依赖声明假设 /
未证且已知不可由现有公理推出 / 无法判定。本表不使用"大概/应该"。

## 档位语义（精确定义）

- **Forced**：在声明结构内唯一确定。证据形式：唯一性定理
  `∀ 满足输入条件的模型, 值 = 具体数值`（IndependenceCheck 的
  `*_unique_of_base / *_unique_of_orders`，或既有值定理）。
  注意：Forced 的量所依赖的结构输入自身可能是 Free（见表内"依赖"列）。
- **Free**：取值不受五字段公理（CompilerAxiom）约束。
  证据形式：`no_determiner` 机制——不存在
  f : CompilerAxiom ℕ ℕ → V 使 f(字段)=值对模型族全体成立
  （第三轮任务 A 的强独立性定理）。即：该值不是五字段的任何函数。
- **External**：必须来自假设/经验参数。证据形式：
  (a) 框架外字面值出现在公式中且有反模型（换值则结果变、公理不变）；
  (b) 该量作为定理前提（hypothesis）出现在陈述里。

## 通用事实（适用于全表）

相对五字段公理（CompilerAxiom 五字段），**所有**数值量都不被约束——
字段核实结论：五字段类型与陈述不含任何数值常数、不引用 Foundation 的
totalClosure / observerBridge / inverseFineStructure / p1–p4
（见 IndependenceCheck.lean 第三轮任务 A 节头注释 + 模型群）。
因此 Free 档在本表中的完整含义是：
**"该值在声明结构内也无规范来源"（字面/非规范公式/字面指数），
且不被五字段公理约束**。Forced 档的量同样不被五字段公理约束，
但它们由声明结构（基底 + 规范对象）唯一决定。

## 主表

| 量 | 档 | 定理（Lean 名） | 证明机制 | 依赖的假设清单 |
|---|---|---|---|---|
| 42 = e₁²−e₃ | Forced | `IndependenceCheck.forty_two_unique_of_base`；值定理 `QuantumCorrection.e1_sq_sub_e3_eq_p1p2p4` | 唯一性：∀ 基底=(2,3,5,7) 的模型，e₁²−e₃=42 | 素基底取值（必要性：任务 C 测试 1 反模型）。**第四/五轮补充**：满足 e₁²−e₃=p₁p₂p₄ 的基底 {2,3,5,7} **不唯一**（[1,12]⁴ 内 36 解 7 族，全局 Vieta 无穷链）；但在**素数基底类**中它是**字典序最小解**（`prime_solution_lex_min`，全局定理）+ [1,12]⁴ 内素数解恰为其六排列（`primeSolsUpTo_12_eq`）——基底由"最小素数解"原理刻画（原理本身是诠释假设，见假设清单 6）。与 Forced 档不冲突：本行证"给定基底 (2,3,5,7) 时值必为 42" |
| 105 = p₂·p₃·p₄ | Forced | `IndependenceCheck.one_o_five_unique_of_base`；值定理 `ObserverLayering.alpha_level_n_eq_105` | 唯一性：同上形式 | 素基底取值 |
| 420 = lcm(12,60,168)/2 | Forced | `IndependenceCheck.totalClosure_unique_of_orders`；值定理 `Foundation.totalClosure_eq_420` | 唯一性：∀ 群阶=(12,60,168) 的模型，paramClosure=420 | 群阶取值（Free，见其行）+ "/2" 规则（必要性：任务 C 测试 2） |
| 840 = lcm(12,60,168) | Forced | `IndependenceCheck.eight_forty_unique_of_orders` | 唯一性 + 840 = 2·totalClosure | 群阶取值 |
| 289 = e₁² | Forced | `IndependenceCheck.two_eighty_nine_unique_of_base`；值定理 `Foundation.darkEnergyNum_eq_289` | 唯一性 | 素基底取值 |
| 8 = p₁³ | Forced | `IndependenceCheck.eight_unique_of_base` | 唯一性 | 素基底；注意：closure_sequence_extended 中 8 为字面，与 p₁³ 的链接是 MinimalCost §4 注释级（未形式化） |
| 12 | Free | `IndependenceCheck.order12_not_determined_by_fields` | no_determiner（同字段、值 420→5460） | 无（定义选择） |
| 60 | Free | `IndependenceCheck.order60_not_determined_by_fields` | no_determiner（值 420→5124） | 无（定义选择） |
| 168 | Free | `IndependenceCheck.order168_not_determined_by_fields` | no_determiner（值 420→5070） | 无（定义选择） |
| 64 = 2⁶ | Free | `IndependenceCheck.level64_not_determined_by_fields` | no_determiner（指数 6→5 值变）；指数 6 无规范结构来源 | 无（字面指数） |
| α⁻¹ = 137+9/250 | Free | `IndependenceCheck.alpha_inv_not_determined_by_fields`；值定理 `Foundation.inverseAlpha_eq_137_036`（给定 P 与公式后唯一） | no_determiner（基底 (2,3,5,7)→(2,3,7,7)，值 137+9/250→137+9/686） | 基底选择 + 公式选择（p₁^p₄+p₁^p₂+1+p₂²/(p₁p₃³) 为非规范多项式）；物理匹配另需经验输入（CODATA，见 External 行） |
| 250/9 = p₁p₃³/p₂² | Free | `IndependenceCheck.bridge_not_determined_by_fields`；值定理 `ObserverLayering.observerBridge_mkBase_eq_250_over_9` | no_determiner（p₃ 槽 5→7，值 250/9→686/9） | 基底选择 + 公式选择（p₁p₃³/p₂² 为非规范单项式） |
| Ω_Λ（编码值 289/420） | Forced | `IndependenceCheck.omega_Lambda_encoding_unique_of_base`；值定理 `PhysicalConnect.omega_values_exact`、`PhysicalConnect.omega_Lambda_eq_darkEnergyNum_ratio` | 唯一性（分子=289-unique、分母=420-unique 复合） | 素基底 + 群阶 + "/2" 规则。**限定**：本档针对 289/420 这一编码值；"该分数即暗能量密度占比"的物理诠释未形式化（不进档位） |
| Ω_Λ（观测对应） | External | 前提证据：`ObserverLayering.alpha_inv_absolute_error_bounded (h_obs : ... = 137.035999206)` 同型模式——经验值作为定理前提 | 经验值（Planck 2018 的 Ω_Λ ≈ 0.688）在代码库中未以任何定理前提形式针对 Ω_Λ 出现，此处按 (b) 类证据的缺失如实登记：**物理对应主张未形式化** | Planck 2018 观测数据（框架外） |
| H₀ = α⁻¹·30/61 | External | `IndependenceCheck.hubble_not_determined_by_fields`（=任务 A 应用 5，含 `hubbleModel_30_eq_hubbleConstant`） | (a)+(b)：30/61 不属于基底 P（MinimalCost 文件头诚实声明）；30 槽位反模型（30→31 值变、公理不变）；30/61 的选择以匹配经验 H₀≈67.4 为目标 | 30、61（框架外字面）+ α⁻¹（Free 行）+ 经验 H₀ 值 |

注：α⁻¹ 的"物理对应"在 ObserverLayering.lean:187-189 中以定理前提
`h_obs : observed_energy ... = 137.035999206`（CODATA 2018）出现，
这是 External 证据类型 (b) 的直接实例；该行归入 α⁻¹ 物理匹配，
与 α⁻¹ 编码值的 Free 档不冲突（一个量可以"编码 Free + 对应 External"，
本表按编码值定档，对应关系写入依赖列）。

## 假设清单（本图谱引用的全部声明假设）

1. **素基底 P = {2,3,5,7}**（Foundation.p1–p4 / MinimalCost.mkBase）
   ——地位：定义选择（Forced 行的输入）；必要性已测（任务 C 测试 1）。
2. **群阶 12/60/168**（Foundation.A4_order/A5_order/PSL27_order）
   ——地位：Free（三阶各有 no_determiner 定理）。
3. **lcm 闭包规则 "/2"**（Foundation.totalClosure 的构造）
   ——地位：定义选择；必要性已测（任务 C 测试 2："/3" 得 280≠420）。
4. **closure_sequence_extended 的字面模式**（8/64/420/840/…）
   ——8 有注释级来源 p₁³；64 的指数 6 无来源（Free，有定理）。
5. **CODATA 2018 / Planck 2018 经验数据**
   ——只以定理前提出现（如 h_obs），不进入任何 W1 定理结论。
6. **基元选择原理"宇宙取最小素数解"**（第五轮新增）
   ——地位：诠释/声明假设。最小性本身**已证**
   （`prime_solution_lex_min`：(2,3,5,7) 是 42-关系在素数基底类中的
   字典序最小解；[1,12]⁴ 内素数解恰为其六排列）；
   "宇宙如此选择"是诠释层主张，未形式化。
7. **层级映射假设"物理宇宙 ≃ ℕ 型层级分解结构"**（第六轮新增）
   ——地位：诠释/声明假设。形式模型内**已证**：不可无限分解
   （`no_infinite_decomposition`：无穷真因子分解链不存在）、
   原子层固定（`prime_factorization_unique`，FTA）、
   层级组成性（`tower_determined_by_individuals`：上层量 = 下层量的
   函数）、层级分离（`hierarchy_picture`：基本公理不直接决定全集层值）。
   "物理宇宙如此运作"是诠释层主张；"基本律影响递减"的定量意义
   未定义、未证。

## 本图谱不证明什么

- 不证明物理宇宙不可无限分解（第六轮只证形式模型 ℕ 分解结构的
  良基性；映射到物理宇宙是假设 7）。
- 不证明素基底必须是前四个素数（只证它对 42-恒等式必要；
  第五轮补强：在素数基底类中它是字典序最小解——最小性已证，
  "宇宙取最小素数解"这一选择原理本身仍是诠释假设）。
- 不证明 "/2" 是正确规则（只证 420 依赖它）。
- 不证明任何量的物理取值正确（W2/W3 层，需经验输入）。
- 不把 Ω_Λ/H₀ 的物理诠释当作已形式化结论。

## 通用结构层（任务 D）

`ClosureSystem`（basis : List ℕ, divisor : ℕ, 正性）+ `eval`
（IndependenceCheck 第三轮任务 D 节）：物理无关的闭包抽象。
Foundation.totalClosure 与 MinimalCost.closure_N 都是
basis=[12,60,168]、divisor=2 的实例。

- 定义层引理：`ClosureSystem.eval_determined`（定义层面唯一性，rfl）、
  `ClosureSystem.eval_cons`（头部一致性 = 并入新约束取 lcm，rfl）。
- 除数反单调：具体判定 `ClosureSystem.eval_anti_mono_concrete`
  （840/6 = 140 ∣ 840/2 = 420）；**一般形式已在第四轮闭合**：
  `nat_div_div_dvd`（∀ d₁ ∣ d₂ ∣ L, L/d₂ ∣ L/d₁，无需正性假设）
  + `ClosureSystem.eval_anti_mono_divisor`（消费前者；
  前提如实写明：需 d 整除基底 lcm，840/9 ∤ 840/3 反例登记）。
- 基底扩张单调（第四轮新增 D1）：`ClosureSystem.eval_mono_cons`
  ——x > 0 时并入新元素闭包值不减；**前提 x > 0 必需**
  （x = 0 时 lcm 0 fold = 0 反例，docstring 写明）。
- 最小基：`canonicalClosure_minimal_basis`——{60,168} 是 420 的
  最小子基（去 12 值不变＝冗余；去 60 或去 168 值变）。
  该结论与物理叙事无关，纯由 decide 可判定实例构成。

## 第四轮：Ω-和等价（任务 B，2026-11-04）

把第三轮"数值巧合"升级为可检验陈述（IndependenceCheck 第四轮任务 B 节）：

- **分子固定下等价**：`altOmegaSum_eq_one_iff (hN : 0 < N) :
  altOmegaSum N = 1 ↔ N = 420`——分子 (20,111,289) 固定时，
  "Ω-和 = 1" 与 "闭包值 = 分子和 420" 等价（底层泛用引理
  `frac_sum_eq_one_iff`：(a/N+b/N+c/N:ℚ) = 1 ↔ N = a+b+c）。
- **跨分子族反例（如实登记）**：`omega_sum_one_with_N_ne_420`——
  (1/3+1/3+1/3:ℚ) = 1 且 3 ≠ 420："和 = 1" 单独不刻画 420，
  等价必须以分子固定（或分子和固定）为前提。
- 该 iff 的内容是分子和恒等式 20+111+289 = 420 的具体化，
  不是守恒原理推论；分子本身仍由基底/ω 公式定义给出（Free/定义选择层）。

---

## 第十一轮：V1 因果-振幅层的决定性（2026-11-06）

针对用户问题 #2「V1 的因果性与振幅层能否作为独立结构层架在 v23 之上」，
在 `CSQIT_V1Bridge/CausalAmplitudeLayer.lean` 中给出决定性判定。
判定四档：已证 / 依赖声明假设 / 未证且已知不可由现有公理推出 / 无法判定。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 振幅相位 S 由 amplitude 唯一确定 | **已证（Forced）** | `actionPhase_reconstructs_amplitude` | `toCircle(S(α)) = amplitude(α)`，S 是 amplitude 的唯一相位提升 |
| S 对组合的加法性 | **已证（Forced）** | `actionPhase_add` | `S(α∘β) = S(α) + S(β)`（在 Real.Angle 中） |
| S 的单射性 | **已证（Forced）** | `actionPhase_injective` | 由 amplitude_injective 推出 |
| 因果偏序可由 compose 均匀导出 | **未证且已知不可由现有公理推出** | `no_uniform_compatible_order` | 对所有模型的均匀相容严格偏序不存在 |
| 因果偏序在无右单位元模型上可构造 | **依赖声明假设** | `conditional_order` | 模型类假设 `∀ x y, x∘y ≠ x` 下，可达性关系是严格偏序 |
| 因果后继 ⇒ 相位非零 | **已证（Forced）** | `phase_zero_implies_right_id` + `no_right_id_implies_all_phases_nonzero` | `S(γ)=0 ⇒ γ 是右单位元`；无右单位元模型上所有 S(γ)≠0 |
| 含幂等元的模型上无层 | **已证（Forced，否定）** | `no_layer_when_idempotent` | `∃ α, α∘α=α ⇒ ¬∃ layer` |
| 退化模型（Unit）上无层 | **已证（Forced，否定）** | `no_layer_on_trivial` | 退化模型含幂等元，故无层；蕴含无均匀构造 |
| V1 因果-振幅层在无右单位元模型上存在 | **依赖声明假设** | `layer_constructible_on_no_right_id` | 条件存在性（Nonempty），模型类假设为前提 |

**决定性结论**：振幅层 S 是 Forced（由 AxiomC 唯一导出）；因果偏序不是 Forced
（无均匀导出），但在无右单位元模型类上是「依赖声明假设」（条件可构造）。
二者组合的独立层在该模型类上可构造且满足因果-相位相容，
但不可对所有模型均匀构造（幂等元模型为障碍）。整体档位：**B（依赖声明假设）**。

## 第十二轮：层的非空洞性与三条收口（2026-11-07）

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 层在具体无限模型上存在 | **已证（Forced，存在性）** | `witness_layer_nonempty` | `(ℕ, a+b+1, exp(i(n+1)·π√2))` 同时满足 AxiomA/AxiomC 且无右作用元 |
| 见证模型振幅非平凡 | **已证（Forced）** | `witness_amplitude_zero_ne_one` | `amplitude 0 = exp(iπ√2) ≠ 1` |
| 见证模型相位全非零 | **已证（Forced）** | `witness_phase_ne_zero` | 无右作用元的直接推论 |
| 可达序是所有相容序的最小元 | **已证（Forced）** | `reachable_subset_of_compatible` | 任何相容严格偏序都包含 `β = α∘γ ∧ β ≠ α` |
| 作用量唯一性 | **已证（Forced）** | `actionPhase_unique` | 重构同一 amplitude ⇒ `S = actionPhase`，`c = 0` |
| 五字段下不动点唯一 | **已证（否定）** | `no_uniform_fixed_point_unique_five` | 左投影模型每点都是不动点，唯一性不成立 |

**决定性更新**：

- G7 的必要性条件**非空**：层不靠退化模型，也不靠外加序；「无限」限制是实质的。
- G10 把 22 号 §7 的「生成元覆盖下唯一（相差 c）」收紧为**无条件唯一且 c = 0**。
- G11 表明 `CompilerAxiom` 五字段既不保证不动点存在，也不保证唯一；
  唯一性只能由 `AxiomC.amplitude_injective` 提供（`weave_fixed_point_unique`）。

A5（测度刚性）、A2（RG 流）、A1（全息涌现）仍为 **C 档（只能作诠释假设）**，
理由见 `BOUNDARIES.md` §11.6；不写成「待形式化」。

## 第十三轮（2026-11-07）：结构硬边界与因果集

承接第十二轮（§ 上文，G8–G11）。新增三个模块
`StructuralLimits` / `CausalSetWitness` / `NonTotalModel`，
零新增 axiom、零 sorry，不修改 `CSQIT_W1` / `CSQIT_Enhanced`。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 保振幅自映射必为恒等 | **已证（Forced，否定）** | `amplitude_preserving_eq_id` | 只用 `AxiomC.amplitude_injective` |
| 保振幅尺度作用必平凡 | **已证（Forced，否定）** | `amplitude_scale_action_trivial` | 不需要作用律，对任意参数族成立 |
| 振幅层对称群平凡 | **已证（Forced）** | `amplitude_symmetry_subsingleton` | 对称子类型是单元素 |
| AxiomC 模型 `compose` 交换 | **已证（Forced）** | `compose_comm_of_axiomC` | 无条件版，实例化 `TwoAspectNoFinite` |
| 层中复合是双方上界 | **已证（Forced）** | `layer_common_upper_bound` | `α ≺ α∘β` 且 `β ≺ α∘β` |
| 层序向上定向 | **已证（Forced）** | `layer_upward_directed` | 任意两元素有共同上界 |
| 层无幂等元、无极大元 | **已证（Forced）** | `layer_compose_self_ne` / `layer_no_maximal` | 每事件有后继 |
| 每步有两个直接前驱 | **已证（Forced）** | `layer_step_two_predecessors` | 方向信息不可由 compose 导出 |
| `input` 恒为空 | **已证（Forced，否定）** | `boundary_input_constant` / `causal_boundary_constant` | CompilerAxiom 与 AxiomA 两版 |
| 只经 input 的映射必常值 | **已证（Forced，否定）** | `boundary_determined_constant` / `boundary_determined_not_injective` | 边界通道退化 |
| 见证模型可达序 = 严格 `<` | **已证（Forced）** | `witnessReach_iff_lt` | — |
| 见证模型是局部有限因果集 | **已证（Forced）** | `witness_is_locallyFiniteCausalSet` | `LocallyFiniteCausalSet ℕ witnessReach` |
| 见证模型因果序是全序 | **已证（Forced）** | `witnessReach_total` | 线性时间实例 |
| 乘积模型满足 AxiomA/AxiomC | **已证（Forced）** | `pairAxiomA` / `pairAxiomC` | 振幅单射用 `√2,√3` 线性无关 |
| 乘积模型可达序非全序 | **已证（否定）** | `pairReach_not_total` | `(1,0)` 与 `(0,1)` 不可比 |
| 存在非全序因果层 | **已证（Forced，存在性）** | `exists_nontotal_causal_layer` | `pairLayer` |

**决定性更新**：

- **线性全局时间不被 v23 强制**（G16 链、G17 非链）：这是**模型相关**性质，
  不能写成 Forced 的全局定律；V1 若要求线性时间，必须新增结构（B）。
- **方向信息不可由 compose 导出**（G14）：AxiomC 强制交换；要求非交换
  有向复合则与框架冲突（D）。
- **A1 的唯一形式化通道退化**（G15）：`input ≡ []`，经此通道的全息映射
  为常值；A1 整体仍 C。
- **A2 的振幅层实现被否定**（G12）：保振幅自映射恒等；完整 RG 语义仍 C。
- **A5 无变化**：仍缺测度论层，保持 C。

构建验收：`LAKE_JOBS=1 lake build` 全量成功，**2345 jobs**；单进程、无并发。

## 第十五轮（2026-11-07）：作用量的规范自由度与有序 operad 不可嵌入

承接 `BOUNDARIES.md` §14（G18–G19；该轮只记入 BOUNDARIES，未重复记入本表）。
本轮新增两个独立模块 `GaugeAndEndo.lean`（G20–G21）与
`OperadImpossibility.lean`（G22–G23），零新增 axiom、零 sorry，
不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有四个 V1Bridge 文件。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 无理相位振幅族单射 | **已证（Forced）** | `circleAmplitude_injective_of_irrational` | 任意无理 `s`，`n ↦ exp(i(n+1)πs)` 单射；把 √2 特例一般化 |
| 同一 compose 存在第二个 AxiomC | **已证（Forced，存在性）** | `altAxiomC` | 相位角取 `2√2`，与 `witnessAxiomC` 共用 `(ℕ, a+b+1)` |
| 两个振幅在 0 处不同 | **已证（Forced，否定）** | `altAmplitude_zero_eq_sq` / `altAmplitude_zero_ne_witness` | `alt(0)=z²≠z`（`z≠0,1`） |
| 作用量不由 compose 决定 | **已证（Forced，否定）** | `actionPhase_not_determined_by_compose` | 同一 AxiomA 上两个 AxiomC 给出不同 S(0) |
| 见证模型自同态全分类 | **已证（Forced）** | `witnessEndo_classification` | `φ(n)=φ(0)+n(φ(0)+1)` |
| 自同态保振幅 ⇔ φ=id | **已证（Forced）** | `witnessEndo_amplitude_iff` | 只看 `n=0` + 振幅单射 |
| 非平凡保序流存在但不满射 | **已证（Forced，否定）** | `doubleEndo_strictMono` / `doubleEndo_not_surjective` | `n↦2n+1`：严格递增、单射、0 不在像中 |
| 非平凡流必改振幅 | **已证（Forced，否定）** | `doubleEndo_not_amplitude_preserving` | 与 G12 合起来封死「保 S 的流」 |
| 结合律消灭括号结构 | **已证（Forced，否定）** | `treeEval_eq_power_leafCount` / `treeEval_not_injective` | 树值只依赖叶子数 |
| 有序 operad 不能忠实嵌入 | **已证（Forced，否定）** | `no_faithful_ordered_embedding_axiomA` | 任意 `AxiomA` 上无单射装配 |
| 非平凡载体无自生成满射 | **已证（Forced，否定）** | `no_surjective_self_pi` | 对角化；G3 的 Bool 反例推广到所有非平凡 α |

**决定性更新**：

- **A5 的最小代数翻译被否定（A）**：S 不是 compose / 因果结构的函数；
  同一 `compose` 上存在两个合法 `AxiomC` 给出不同 `actionPhase`。
  这与 G10 不冲突：G10 的唯一性是「给定 amplitude 之后」。
  A5 完整测度论语义仍 **C**。
- **A2 的振幅层实现被彻底封死（A）**：非平凡 compose-自同态存在
  （`n↦2n+1`），但全部改变振幅；保振幅映射必为恒等（G12）。
  A2 完整尺度语义仍 **C**。
- **A1 的有序 operad 通道被否定（A）**：不需要交换律，
  `compose_assoc` 已足以使任意有序二叉树装配非单射（G22）。
  A1 的 C*-代数语义仍 **C**。
- **G3 的无限情形缺口关闭（A）**：一般 Cantor 否定覆盖所有非平凡载体；
  A2 的原生 operad 语义（`Φ : O → End(O)`）仍 **C**。

构建验收：`LAKE_JOBS=1 lake build` 全量成功，**2348 jobs**；单进程、无并发。
`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动（`lakefile.lean` +2 roots）。

## 第十六轮（2026-11-07）：振幅层完全分类与颜色 operad 通道否定

承接 `BOUNDARIES.md` §15.6 的两个未封口项。本轮新增两个独立模块
`AxiomCClassification.lean`（G24）与 `ColoredOperadNoGo.lean`（G25），
零新增 axiom、零 sorry，不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有
V1Bridge 文件。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 振幅层一个点决定全部 | **A（已证 Forced）** | `amplitude_eq_pow_of_witness_compose` | 任何 AxiomC 在 witness compose 上 `amplitude n = c^(n+1)`，`c := amplitude 0` |
| 幂振幅单射判据 | **A（已证 Forced）** | `injective_pow_iff_not_root` | `\|c\|=1` 时 `n ↦ c^(n+1)` 单射 ⟺ `c` 非单位根 |
| 非单位根圆点反向构造 AxiomC | **A（已证 Forced）** | `powAxiomC` | `@[implicit_reducible]` def，不注册 instance |
| AxiomC 相等判据 | **A（已证 Forced）** | `axiomC_eq_iff_zero_eq` | 相等 ⟺ 0 处振幅相等；数据无冗余 |
| 作用量参数化 | **A（已证 Forced）** | `actionPhase_powAxiomC_smul` | `S(n) = (n+1) • S(0)`；作用量层无独立自由度 |
| 见证参数非单位根 | **A（已证 Forced）** | `witness_not_root` | `exp(iπ√2)` 落在分类空间内 |
| 有色保单位表示必不忠实 | **B（新增定义后已证）** | `colored_representation_not_injective` | 颜色 ≥ 2 时不同颜色的单位操作碰撞 |
| 双颜色见证实例 | **B（新增定义后已证）** | `trivialRep_not_injective` | `Color = Bool` 的具体碰撞 |
| compose 通道至多单色 | **B（接口陈述）** | `colored_faithful_iff_subsingleton_color` | 忠实 ⟺ 颜色坍缩为单点 |

**决定性更新**：

- **G20 升级为完全分类（A）**：见证 compose 上的振幅层 =
  `{c^(n+1) : c ∈ 圆, c 非单位根}`，与单点参数 `c` 一一对应；
  `altAxiomC` 只是 `c²` 成员。**振幅层无更多自由度可挖**——
  它的全部内容 = 单点相位的整数倍扫描（G24a + G24e）。
  结合 G21：同一 compose 上「因果-振幅」组合的全部自由度 =
  `(φ(0), c)` 两点数据，且两者独立。
- **A1 operad 通道三重封死**：有序性（G22，A）、颜色性（G25，B）、
  多输入（G22 树值塌缩，A）。A1 的 C*-代数语义仍 **C**。
- **新登记未解决**：一般模型上 AxiomC 分类（G24 只覆盖 witness
  compose）；多载体有色表示（需载体族类型层）。

构建验收：单模块构建成功（G24 259s，G25 257s）；`LAKE_JOBS=1 lake build`
全量单进程成功。`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动
（`lakefile.lean` +2 roots）。

## 第十七轮（2026-11-07）：一般模型上的 AxiomC 空间（G26–G28）

承接上一轮新登记的未做项「一般模型上 AxiomC 分类」。本轮新增模块
`GeneralModelClassification.lean`（G26 一般障碍 + G27 加法模型完全
分类 + G28 分类空间双射），零新增 axiom、零 sorry，不修改
`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 幂等元必映到 1 | **A（已证 Forced）** | `amplitude_eq_one_of_idempotent` | 任意模型、任意载体；乘法性 + 非零消去 |
| 左单位元映到 1 | **A（已证 Forced）** | `amplitude_eq_one_of_left_unit` | 幂等元的特例 |
| 左吸收元 ⟹ AxiomC 空间为空 | **A（已证 Forced）** | `no_axiomC_of_left_absorbing` | 非平凡载体；全部振幅被迫为 1，与单射矛盾 |
| 右吸收元 ⟹ AxiomC 空间为空 | **A（已证 Forced）** | `no_axiomC_of_right_absorbing` | 对称机制 |
| 两个不同幂等元 ⟹ 空间为空 | **A（已证 Forced）** | `no_axiomC_of_two_idempotents` | 两者都被迫到 1 |
| 左吸收模型空空间（具体实例） | **A（已证 Forced）** | `no_axiomC_leftAbsorbing` | `leftAbsorbingAxiomA`（`compose a b = a`，leftProjection 的 AxiomA 版） |
| 加法模型分类主引理 | **A（已证 Forced）** | `amplitude_eq_pow_of_add` | `amplitude n = (amplitude 1)^n`；幂等元 0 迫 `amplitude 0 = 1`，参数退到 1 处 |
| 加法模型单射判据 | **A（已证 Forced）** | `injective_pow_zero_iff_not_root` | `n ↦ c^n` 单射 ⟺ `c` 非单位根 |
| 加法模型构造方向 | **A（已证 Forced）** | `addPowAxiomC` | `@[reducible]` def，广义到任意 `compose a b = a+b` 模型 |
| 加法模型相等判据 | **A（已证 Forced）** | `axiomC_add_eq_iff_one_eq` | 相等 ⟺ 1 处振幅相等；数据无冗余 |
| 加法模型作用量参数化 | **A（已证 Forced）** | `actionPhase_addPowAxioC_smul` | `S(n) = n • S(1)`（对照 G24e 平移一位） |
| 加法模型非空性 | **A（已证 Forced）** | `addAxiomCOfWitness` | 见证参数 `exp(iπ√2)` 给出具体成员 |
| 平移映射 add → witness | **A（已证 Forced）** | `shiftAxiomC` | `(shift χ)(n) = χ(n+1)` |
| 平移映射 witness → add | **A（已证 Forced）** | `unshiftAxiomC` | `(unshift ψ)(n) = ψ(0)^n`（显式 `@AxiomC.mk` 构造） |
| 往返 I / II | **A（已证 Forced）** | `unshift_shiftAxiomC` / `shift_unshiftAxiomC` | 振幅函数层面互逆 |
| 两分类空间同构 | **A（已证 Forced）** | `axiomC_shift_bijective` | 同一参数 c 的两种求值，振幅层无本质差异 |
| 参数对应 | **A（已证 Forced）** | `shiftAxiomC_param` / `unshiftAxiomC_param` | 双射不改变 U(1) 相位数据 |

**决定性更新**：

- **AxiomC 空间呈三态结构（全部 A）**：空（含两个幂等元或吸收元的
  模型，G26c/d/e）／单参数非空（witness：`c^(n+1)` 参数在 0；add：
  `c^n` 参数在 1，G24+G27）／两非空空间同构（平移双射，参数不变，
  G28）。振幅层「是什么」的答案不依赖具体模型形态——凡非空，就
  是一个非单位根圆点的幂扫描。
- **幂等元障碍解释参数点差异**：add 含幂等元 0 → `amplitude 0 = 1`
  被迫 → 自由参数退到 1 处；witness 无幂等元 → 参数留在 0 处（G26a）。
- **新登记未解决**：任意 AxiomA 模型的完整分类（非吸收、非加法型
  开放）；G28 双射只连 witness 与 add；有限载体上 AxiomC 可非空
  （参数必为单位根，与 G7「层要求无限载体」对照，未形式化）。

构建验收：单模块 268s；`LAKE_JOBS=1 lake build` 全量单进程成功
（2351 jobs，0 error）。`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge
文件零改动（`lakefile.lean` +1 root）。

## 第十八轮（2026-11-08）：因果层唯一性二分与 RG 流刚性（G29–G33）

承接用户两个主问题：(i) 因果偏序能否从现有结构导出；(ii) 因果性与
振幅层能否作为独立结构层。此前的否定式回答（G1/G6）没有触及「唯一性」
与「流」。本轮新增 `OrderRigidity.lean`（G29–G32）与
`FiniteSeparation.lean`（G33），零新增 axiom、零 sorry。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 全序 ⇒ 相容严格偏序唯一 | **A（已证 Forced）** | `eq_reach_of_reach_total` | 纯 `AxiomA`，不需 `AxiomC`；可达关系全 ⇒ 任何相容序 = 可达 |
| 见证模型因果序唯一 | **A（已证 Forced）** | `witness_order_unique` | `compose a b = a+b+1` 上唯一相容序 = `<` |
| 见证模型任意两层同序 | **A（已证 Forced）** | `witness_layer_order_unique` / `witness_two_layers_same_order` | 振幅可不同，因果序必相同 |
| 乘积模型存在第二个相容序 | **A（已证 Forced）** | `pairAltOrder` + `pair_causal_order_not_unique` | 只加一条边 `(1,0)≺(0,1)` 并取传递闭包 |
| 唯一性二分 | **A（已证 Forced）** | `causal_order_uniqueness_dichotomy` | 全序 ⇒ 唯一；非全序上界模型 ⇒ 不唯一 |
| 自同态严格单调 | **A（已证 Forced）** | `witnessEndo_strictMono` | 分类式 `φ n = φ0+n(φ0+1)` 直接给出 |
| 自同态是序嵌入 | **A（已证 Forced）** | `witnessEndo_order_iff` | `φ a < φ b ↔ a < b` |
| 自同态保持因果序 | **A（已证 Forced）** | `witnessEndo_preserves_causal_order` | 全部 RG 流保持因果序 |
| 保振幅自同态 = 恒等 | **A（已证 Forced）** | `witnessEndo_amplitude_preserving_eq_id` | 强化 G12：`φ0=0` 加分类式 ⟹ `φn=n` |
| 满射自同态 = 恒等 | **A（已证 Forced）** | `witnessEndo_surjective_eq_id` | 不存在非平凡粗粒化流 |
| RG 流结构总结 | **A（已证 Forced）** | `rg_flow_structure` | 因果序不变 / 振幅极脆 / 不可满射 |
| 有限载体上 AxiomA | **A（已证 Forced）** | `boolAxiomA` | `C = Bool`，compose = 异或 |
| 有限载体上 AxiomC | **A（已证 Forced）** | `boolAxiomC` | 振幅 `false↦1, true↦-1`：单射、单位模、乘法性 |
| 有限载体振幅为单位根 | **A（已证 Forced）** | `bool_amplitude_pow_two` | 二次单位根；对照 G19 |
| 有限载体无因果层 | **A（已证 Forced）** | `bool_no_causal_layer` | 引用 G7 `no_layer_of_fintype` |
| 振幅层与因果层逻辑独立 | **A（已证 Forced）** | `amplitude_without_causality` | G7 的限制非空真 |

**决定性更新**：

- **「因果层是独立结构层」不是普遍命题，而是模型依赖的二分**：
  全序模型上因果序被 `compose` 唯一钉死（G29，A）；非全序模型上
  才出现真实选择（G30，构造性，A）。这把用户问题 (ii) 的答案从
  「能/不能」细化为「在什么模型上能」。
- **RG 流把因果与振幅彻底分开**：所有自同态都保持因果序，但只有
  恒等保振幅，且没有非平凡满射流（G31/G32，A）。这是 V1 A2 在 v23
  中最锐利的最小翻译。
- **两层逻辑独立获得正面证据**：有限载体 `Bool` 上振幅层存在
  （单射、单位模、单位根），因果层不存在（G33，A）。此前 G7 只给
  「有限 ⟹ 无因果层」，未证明前件非空；本轮补上，G7 非空真。
- **工具层阻塞如实登记**：`ZMod`/`CircleAddChar` 导入触发 Mathlib
  代数塔 >30 分钟重编译（WSL + `/mnt/d`），已终止；改用 `Bool`
  最小模型，未产出任何伪造结果。一般 `n` 版本登记为未做。

构建验收：`OrderRigidity` 284s、`FiniteSeparation` 238s；
`LAKE_JOBS=1 lake build` 全量单进程成功（2353 jobs，0 error）。
`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动
（`lakefile.lean` +2 roots）。

## 第十九轮（2026-11-08）：唯一性二分的一般化（G34）

闭合 §18.6 登记缺口「G30 二分的一般反命题（非全序 ⇒ 必不唯一）
未证」。新增 `OrderUniqueness.lean`，把二分推广到任意 `AxiomA`
模型。核心观察：无右作用元模型上，单步可达序 ρ 自身就是相容严格
偏序——结合律把回头路压成单步，无右作用元把单步回头路排除，
两步合起来消灭一切环，因此不需要传递闭包。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| ρ 反自反/传递/相容 | **A（已证 Forced）** | `oneStepReach_irrefl/_trans/_compat` | 传递性 = 结合律 + 无右作用元；纯 `AxiomA` |
| 相容序存在 ⟺ 无右作用元（关系级） | **A（已证 Forced，零公理）** | `exists_compatible_order_iff_no_right_id` | 纯 `AxiomA`，强于 G6 层级版本（后者需 `AxiomC`） |
| ρ 是最小相容序 | **A（已证 Forced）** | `oneStepReach_subset_of_compatible` | G9 的一般化重述 |
| 全序 ⇒ 相容序两两逐点等价 | **A（已证 Forced）** | `compatible_orders_agree_of_reach_total` | G29a 的封装 |
| 非全序 ⇒ 存在两个不同相容序 | **A（已证 Forced，零公理）** | `compatible_order_not_unique_of_reach_not_total` | `extReach`：只加一条边 x₀≺y₀ 并闭包；闭合 §18.6 缺口 |
| **唯一性二分（关系级）** | **A（已证 Forced）** | `causal_order_unique_iff_reach_total` | 无右作用元模型上：唯一 ⟺ ρ 全序；任意模型 |
| **唯一性二分（层级）** | **A（已证 Forced）** | `layer_order_unique_iff_reach_total` | V1 因果-振幅层的因果序满足同一二分 |
| 见证模型 = 「唯一」侧实例 | **A（已证 Forced）** | `witness_order_unique_general` | 只引用 `witnessReach_total`，不再引用模型具体构造 |
| 乘积模型 = 「不唯一」侧实例 | **A（已证 Forced）** | `pair_relation_order_not_unique` | 只引用 `pairReach_not_total` + 一般构造 |
| 相容序升格为层（非封装） | **A（已证 Forced）** | `compatibleOrderLayer` | `causalOrder` 字段定义地等于输入序；G6(d) 的投影可用形式 |

**决定性更新**：

- **G30 的一般反命题闭合（A）**：「非全序 ⇒ 必不唯一」现在对任意
  无右作用元模型成立，不再限于乘积模型。二分两侧在任意模型上双向
  等价，G29b/c/d/G30c 全部成为实例。
- **因果层自由度的最终刻画**：恰且仅由「时空中存在 ρ-不可比事件」
  产生。用户问题 (i) 的答案定形：因果序不被「导出」为唯一对象，
  而是被二分——唯一性等价于可判定的模型性质（ρ 全序）。
- **公理核验**：`#print axioms` 确认 G34d/G34-pre 零公理依赖；
  其余仅 `[propext, Classical.choice, Quot.sound]`（choice 来自
  by_contra/push_neg）。零 sorryAx、零新增公理。

构建验收：单模块 0 error（4 轮修复迭代如实记录于 BOUNDARIES §19.5）；
`LAKE_JOBS=1 lake build` 全量单进程成功（**2354 jobs**，0 error）。
`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动
（`lakefile.lean` +1 root）。

## 第二十轮（2026-11-08）：振幅层代数结构与粗粒化刚性（G35–G36）

新增 `CSQIT_V1Bridge.AmplitudeStructure`。核心观察：`AxiomC` 的
`amplitude` 是一个到单位圆的单射幺半同态，单位圆的可消性反向传递
回 `compose`。零新增 axiom、零 sorry。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 右消去律 | **A（已证 Forced）** | `compose_right_cancel` | 任意模型；`comp_rule` + 非零消去 + 单射 |
| 左消去律 | **A（已证 Forced）** | `compose_left_cancel` | 不需要交换性 |
| 幂等元振幅 = 1 | **A（已证 Forced）** | `amplitude_eq_one_of_idempotent` | 任意模型 |
| 幂等元是左/右单位元 | **A（已证 Forced）** | `compose_idempotent_eq_left/_right` | 幂等 ⇒ 双边恒等 |
| 幂等元唯一 | **A（已证 Forced）** | `idempotent_unique` | 至多一个幂等元 |
| 幂等元即右作用元 | **A（已证 Forced）** | `exists_right_id_of_idempotent` | 解释 G5 障碍 |
| 有限载体 ⇒ 双边单位元 | **A（已证 Forced）** | `exists_identity_of_fintype` | 经典有限可消幺半群论证，不用 Group |
| 有限载体 ⇒ 无因果层 | **A（已证 Forced）** | `not_no_right_id_of_fintype` | 与 G7 独立的第二条路径 |
| 有限载体 ⇒ 振幅是单位根 | **A（已证 Forced）** | `amplitude_is_root_of_unity_of_fintype` | 任意有限载体，不只 `Bool`/`ZMod n` |
| 结构总结 | **A（已证 Forced）** | `fintype_amplitude_structure` | 上三条合取 |
| 振幅守恒映射单射 | **A（已证 Forced）** | `amplitude_preserving_map_injective` | 跨载体，不要求保 `compose` |
| 振幅守恒满射 ⇒ 双射 | **A（已证 Forced）** | `amplitude_preserving_surjective_bijective` | 无非平凡粗粒化 |
| 无振幅合并 | **A（已证 Forced）** | `no_amplitude_merging` | G36 的否定形态 |

**决定性更新**：

- **§19.4「一般 n 有限载体（`ZMod n`）」闭合（A）**：不再需要
  `ZMod` 代数塔；定理对任意有限载体成立。`Bool`（G33）成为实例。
- **幂等元语义反转**：幂等元不是退化/吸收，而是**唯一可能的单位元**；
  这把「有限载体不能承载因果层」与「有限载体必有单位元」统一到
  同一机制：`AxiomC` 的消去律 + 有限性 ⇒ 恒等 ⇒ 右作用元。
- **RG 的最小否定形态**：任何保持振幅标注的跨载体粗粒化必为双射。
  非平凡 RG 必须放弃振幅标注，而不是放弃 compose 保持。

未解决：任意 `AxiomA` 模型上 AxiomC 空间的集合级完整枚举（结构约束
已完整，计数/参数化仍开放）；G28 双射推广；多载体有色表示（C）。

构建验收：单模块 255s、0 error；`LAKE_JOBS=1 lake build` 全量
**2355 jobs**、0 error；零新增 axiom、零 sorry；既有文件零改动
（`lakefile.lean` +1 root）。

## 第二十一轮（2026-11-08）：因果层可脱离振幅层独立存在（G37）

新增 `CSQIT_V1Bridge.LayerIndependence`。构造 `NeList = {l : List Bool // l ≠ []}`，
`compose = 拼接`（输入恒空、输出恒 `()`）。零新增 axiom、零 sorry。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 拼接无右作用元 | **A（已证 Forced）** | `neList_no_right_id` | 长度论证：`x++y=x ⟹ y=[]` |
| 该模型 AxiomC 空间为空 | **A（已证 Forced）** | `neList_no_axiomC` | 振幅层迫使交换性，与 `[true]`/`[false]` 矛盾 |
| **因果层存在且振幅层不存在** | **A（已证 Forced）** | `neList_causal_without_amplitude` | G34-pre + G34a 实例化 |

**决定性更新（用户问题 ii）**：V1 的因果性与振幅性在 v23 上**逻辑独立**：
- `Bool`（有限、有单位元）：振幅层存在、因果层不存在（G33 + G35c-2）；
- `NeList`（无限、非交换、无右作用元）：因果层存在、振幅层不存在（本轮）；
- 见证模型：两者同时存在且因果序唯一（G24 + G34）。

**边界**：此处的「因果层」是 G34 意义的相容严格偏序子结构，不是
`V1CausalAmplitudeLayer` 复合类型；后者按定义含 `AxiomC` 与
`phase_compat`，在 `NeList` 上按定义不存在。不主张「完整 V1 层在无
振幅模型上存在」。

构建验收：单模块 0 error；`LAKE_JOBS=1 lake build` 全量 **2356 jobs**、
0 error；`#print axioms` 三条仅依赖 `[propext, Classical.choice,
Quot.sound]`；零 sorryAx、零新增公理；既有文件零改动
（`lakefile.lean` +1 root）。

## 第二十二轮（2026-11-08）：振幅决定组合与因果层（G38–G40）

新增 `CSQIT_V1Bridge.AmplitudeRigidity`。问题起点：G37 证明了
「因果层可无振幅层」，反过来「有振幅层时因果层还有多少自由」未答。
本轮的回答是：**没有自由**——`AxiomC` 的注入性把 `compose` 完全
钉死，因果层随之成为振幅场的函数。零新增 axiom、零 sorry。

| 命题 | 档位 | Lean 证据 | 说明 |
|---|---|---|---|
| 组合相等 ⟺ 振幅乘积相等 | **A（已证 Forced）** | `compose_eq_iff_amplitude_mul` | `compose` 的全部信息压到 `amplitude` |
| 标签乘积唯一钉死组合元素 | **A（已证 Forced）** | `compose_forced_by_amplitude` | 单点形式 |
| 同振幅 ⇒ 同 `compose` | **A（已证 Forced）** | `compose_eq_of_same_amplitude` | 不需 `input`/`output` 相同 |
| 同振幅 ⇒ 同可达序 ρ | **A（已证 Forced）** | `oneStepReach_eq_of_same_amplitude` | 因果层候选空间相同 |
| `x∘y = x` ⟺ `amp y = 1` | **A（已证 Forced）** | `compose_eq_left_iff_amplitude_eq_one` | 右作用元 = 振幅 1 元素 |
| **因果层存在 ⟺ `1 ∉ range(amp)`** | **A（已证 Forced）** | `exists_compatible_order_iff_amplitude_ne_one` | 纯振幅判据；与 G34-pre 等价 |
| 同振幅 ⇒ 因果层存在性相同 | **A（已证 Forced）** | `compatible_order_exists_iff_of_same_amplitude` | 存在性也是振幅的函数 |
| 加法模型无因果层 | **A（已证 Forced）** | `add_no_causal_layer` | `0` 是右作用元 |
| 无限载体：振幅有、因果无 | **A（已证 Forced）** | `add_amplitude_without_causality` | 排除「有限性假象」 |
| 两者皆无的模型 | **A（已证 Forced）** | `leftAbsorbing_no_amplitude_no_layer` | 2×2 第四格 |

**决定性更新**：

- **用户问题 (i) 的最终形态**：由五字段统一导出因果序仍被 G1 否定；
  但在 `AxiomC` 模型上，因果层的**存在性与候选关系**都由振幅场
  唯一决定（G38d/G39b/G39c）。存在性判据极简：`1` 是否在振幅
  值域里。
- **用户问题 (ii) 的最终形态**：独立性是**单向**的。振幅 ⇒ 因果
  （G38/G39）；因果 ⇏ 振幅（G37 `NeList`）。2×2 四格全部有具体
  见证（G40 + G33 + G37），无需有限性假设。
- **与 G20 的相容性**：G20 说同一 `compose` 可有两个不同振幅，
  本轮说同一振幅只能有一个 `compose`。两条合起来刻画了
  `(compose, amplitude)` 的不对称依赖：振幅是更细的数据。

未解决：G40 只是四格见证而非完整分类；V1 A5（路径积分测度、
Pachner 不变性）仍为 **C**。

构建验收：单模块 242s、0 error；`LAKE_JOBS=1 lake build` 全量
**2357 jobs**、0 error；`#print axioms` 全部新定理仅依赖
`[propext, Classical.choice, Quot.sound]`（`add_no_causal_layer`
更少）；零 sorryAx、零新增公理；既有文件零改动（`lakefile.lean`
+1 root）。


## 第二十三轮（2026-11-08）：AxiomC 的幺半群刚性精确来源（G41）

### 本轮目标

确认 AxiomC 对 compose 的全部结构约束（交换、消去律、幂等元判据、
吸收元障碍）是否真的来自**所有四个字段**，还是可以精确收缩。
具体：norm_one（单位模约束 ‖amp α‖ = 1）到底是不可替代的结构
公设，还是可以剥离的纯值域约束？

### 判定过程（纯数学，无新增公设）

1. 检查 G14（compose 交换）的证明：
   - 用了 `comp_rule` + `amplitude_injective` + `mul_comm`
   - **没用到 amp ≠ 0**（只比较相等，不需要消去）
   - **没用到 norm_one**
   - 判定：A

2. 检查 G26a（幂等元必映到 1）的证明：
   - 用了 `comp_rule` + `mul_left_cancel₀ (amplitude_ne_zero e)`
   - `amplitude_ne_zero` 来自 norm_one，但如果我们显式加 amp ≠ 0，
     证明不需要 norm_one
   - 判定：A

3. 检查 G35（消去律）的证明：
   - 用了 `comp_rule` + `mul_left_cancel₀ (amplitude_ne_zero α)` +
     `amplitude_injective`
   - amp ≠ 0 来自 norm_one，但显式加 amp ≠ 0 后不需要 norm_one
   - 判定：A

4. 检查 G38/G39 的证明：
   - 同样用 comp_rule + injective + amp ≠ 0，不需要 norm_one
   - 判定：A

5. 构造 WeakAxiomC 类（去掉 norm_one，显式保留 amp ≠ 0）：
   - WeakAxiomC 模型自动继承 G14/G26/G35 的全部结论
   - 完整 AxiomC 模型自动是 WeakAxiomC 模型（norm_one → amp ≠ 0）
   - 判定：A

6. 哪些性质只在完整 AxiomC（不在 WeakAxiomC）上成立？
   - 值域是 U(1) 而非 ℂ*：是（norm_one 定义）
   - additive/witness 模型 amplitude 参数化 c^(n+1)（c ∈ U(1)）：
     是（值域约束的直接推论）
   - 有限载体 amplitude 为单位根：是（来自 ‖amp‖ = 1 + 有限性）
   - 这些性质是 norm_one **独有的**——它们在 WeakAxiomC 上不成立
   - 判定：性质本身 A；但"norm_one 是纯值域约束"这个结论 A

### 本轮结论

**AxiomC 对 compose 的全部幺半群约束**（交换 + 双消去律 + 幂等元唯一 +
无吸收元 + 有限载体障碍）**完全来自三个字段**：
`comp_rule + amplitude_injective + amp ≠ 0`。

**norm_one 是纯的值域约束**——它把 amplitude 的值域从 ℂ* 收缩到
U(1)，但不影响 amplitude 如何约束 compose 的结构。即便 amplitude
允许取到任意非零复数（ℂ*），compose 仍然是交换、可消、幂等元
唯一、无吸收元。

这是一个可证的结构性发现：AxiomC 的四个字段中，只有三个贡献了
对 compose 的约束；norm_one 是附加的值域选择。

### 边界与未解决

1. AxiomC 存在性充要条件仍未闭合（G26 必要条件 + G27/G24 充分条件
   但仅对特定模型类；一般交换幺半群分类涉及表示理论）
2. G40 四格完整分类仍未闭合
3. V1 A1/A2/A5 仍为 C
4. norm_one 独有的性质（值域 U(1)、参数化形式、有限载体单位根）
   在完整 AxiomC 上仍成立，本轮只是精确刻画了它们是值域约束的
   结果而非结构约束的来源

构建验收：单模块 252s、0 error；`LAKE_JOBS=1 lake build` 全量
**2358 jobs**（+1）、0 error；新定理仅依赖
`[propext, Classical.choice, Quot.sound]`；零 sorryAx、零新增公理；
既有文件零改动（`lakefile.lean` +1 root）。

## 第二十四轮（2026-11-08）：见证模型泛性质、v23 有限模型层判定、因果序导出谱（G42–G44）

### 本轮三问

1. V1 的组合链（见证模型 `(ℕ, a+b+1)`）作为范畴对象是什么？
2. V1 的因果层与振幅层能否架在 v23 的真实有限模型（`Fin 7`/`Fin 8`）上？
3. 因果序的导出谱是否闭合到「最大元」？

### 判定过程（无新增公设）

1. **G42（A）**：定义组合幂 `composePow`，证明
   `g^(a+b+1) = g^a ∘ g^b`（纯结合律），进而
   - 任意同态 `φ` 满足 `φ n = (φ 0)^(n+1)`（`witnessHom_classification`）；
   - 反向成立（`witnessHom_iff_composePow`）；
   - 每个元素实现一个同态（`exists_witnessHom_of_element`）；
   - 同态由 `φ 0` 唯一决定（`witnessHom_unique_of_zero`）。
   即 `Hom(见证模型, C) ≃ C`：见证模型是 v23 签名下的单生成元自由半群。
2. **G42e/f（A）**：目标承载 AxiomC 时振幅为单参数指数
   `amp(φ n) = amp(φ 0)^(n+1)`；非单射同态必周期（`witnessHom_not_injective_periodic`），
   因此无限载体上的 RG 流必单射。
3. **G43（A，含否定）**：在 `Fin n` 上同时构造 `AxiomA` 与 `AxiomC`
   实例（复用增强层 `cyclicAmplitude`），证明：
   - `0` 是右作用元，层必要条件失效（`fin_zero_right_absorbing`）；
   - `Fin n` 上不存在 V1 因果-振幅层（`fin_no_causal_layer`）；
   - 合取判定：振幅层可架 ∧ 因果层不可架
     （`v23Finite_amplitude_without_causality`，含 `Fin 7`/`Fin 8`）。
4. **G44（A，否定式）**：
   - 方向相反的两条边排除一切共同上界（`no_upper_bound_of_opposite_edges`）；
   - 相容序集合无最大元（`no_maximal_compatible_order`）；
   - 乘积模型上两条方向相反的相容严格偏序具体存在
     （`pair_two_compatible_orders_opposite`）；
   - 「纯 AxiomA ⇒ ρ 全序」为假（`not_universally_total`）。

### 本轮结论

**因果序的决定性谱闭合为五格**：

| 问题 | 答案 | 档位 |
|---|---|---|
| ρ 是否由 compose 导出？ | 是（定义性，无需公设） | A |
| 典范最小相容序？ | 存在，即 ρ | A |
| 唯一？ | ⟺ ρ 全序 | A |
| 典范最大相容序？ | 一般不存在 | A |
| 全序性能否普遍导出？ | 不能（乘积反例） | A |

因此：
- **「因果序能从现有结构导出」只在最小序意义上成立**；
  唯一导出需要额外假设 ρ 全序，这不在 `AxiomA` 签名内。
- **v23 有限主体模型上，振幅层可以架、因果层不可以架**；
  层存在严格蕴含载体无限。
- 因果层的唯一性**不是复合的**：见证模型唯一，但其乘积不唯一。

### 历史对照

V4.0 公理 A1.1 声称「因果性由 operad 结构自动保证，无需额外假设」；
V7.1.1 将其改为公理 3。G44d 为该降级提供形式化根据：
抽象 `AxiomA` 签名下不存在全序性定理，乘积模型是 A 档反例。
V4.1「S 只依赖偏序同伦类」也因此至多为 C 档。

### 边界与未解决

1. AxiomC 存在性充要条件仍未闭合（需交换幺半群表示理论）。
2. G40 四格完整分类仍未闭合。
3. V1 A1/A2/A5 仍为 C。
4. G42 只分类 compose 层，未纳入 `input/output` 的完整同态。
5. G43 仅覆盖 `Fin n` 循环编织，未接入素基底 × 闭包 × Ω 和的非循环部分。

构建验收：三个新模块均 0 error、0 sorry、0 axiom；`#print axioms`
仅 `[propext, Classical.choice, Quot.sound]`；全量单进程构建结果与
外部并发记录见 `BOUNDARIES.md` §24.6–24.7。


