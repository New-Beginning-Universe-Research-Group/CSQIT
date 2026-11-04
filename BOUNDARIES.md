# BOUNDARIES · v23.0.0 严格化边界清单（集中式）

> 工作区：`D:\CSQIT-v23-fix`。日期：2026-11-04（第一轮）。
> 判定四档：**已证** / **依赖声明假设** / **未证且已知不可由现有公理推出** / **无法判定**。
> 硬约束现状：零 axiom、唯一真 sorry（GenerationBridge:1427，W2 条件性）、无新增变体。
> 三个残件现状（2026-11-04 实测）：ObserverLayering **已修，实测 0 错**（`lake env lean`，仅风格警告）；GenerationBridge **未修**（30 硬错，未编译）；TheoryFoundations **未修**（注释失衡，纯注释文档不进构建）。修复细节与语义妥协清单见 `D:\CSQIT历史脉络\14_v23修复记录.md`；若该记录未含 OL 修复的全部妥协条目，第二轮补录至此。

---

## §1 常数地位分类（第一轮 C 项定案）

| 常数 | 归属（四档） | 证据位置 | 说明 |
|---|---|---|---|
| α⁻¹ = 137 + 9/250 | **依赖声明假设**（定义选择） | [Foundation.lean:143-144](CSQIT_W1/Foundation.lean#L143-L144)、[MinimalCost.lean:206-208](CSQIT_W1/MinimalCost.lean#L206-L208)；展开定理 Foundation:165-166、MinimalCost:219-229；一致性 [Declaration.lean:118-135](CSQIT_W1/Declaration.lean#L118-L135) | 公式形式为宣言选择；两模块是同一闭式的两种编码（IndependenceCheck 文件头亦注明）；一致性定理已证 |
| 137.035999206（CODATA） | **依赖声明假设**（经验输入，显式参数） | [ObserverLayering.lean:187-188](CSQIT_W1/ObserverLayering.lean#L187-L188) 定理参数 h_obs | 全库唯一塞入点；与 W1 推导层隔离（定理参数形态），该定理因此为空内容（假设→linarith） |
| observerBridge = 250/9 | **依赖声明假设**（定义选择） | [Foundation.lean:148-149](CSQIT_W1/Foundation.lean#L148-L149)；展开 ObserverLayering:158-161 | p1·p3³/p2² 的字面选择 |
| 420 | **依赖声明假设**（定义选择；lcm 计算为已证子步） | [Foundation.lean:108-119](CSQIT_W1/Foundation.lean#L108-L119)：三群阶字面 def + totalClosure := lcm(lcm(12,60),168)/2；totalClosure_eq_420（simp+decide）；另路 MinimalCost:169-177 closure_N = 2·e4 | lcm 展开是真推导（两路殊途同归已证）；三群阶本身是自由 def（见 §2） |
| 42 = e1²−e3 = p1·p2·p4 | **已证**（在 e1/e3 定义之上） | [QuantumCorrection.lean:57-61](CSQIT_W1/QuantumCorrection.lean#L57-L61)（经 e1=17、e3=247 中间定理）；e1/e3 定义 MinimalCost:102-112 | 全库少数真推导恒等式之一；"作为量子修正"的解读是 W3 |
| 105 = p2·p3·p4 | **已证**（在 mkBase 定义之上） | [ObserverLayering.lean:59-106](CSQIT_W1/ObserverLayering.lean#L59-L106) alpha_level_n_eq_105、alpha_level_angle、cos_at_alpha_level | 同上 |
| 8 / 64 / 840 | **依赖声明假设**（定义选择：字面模式匹配） | [Foundation.lean:565-569](CSQIT_W1/Foundation.lean#L565-L569) closure_sequence_extended | 0→8, 1→64, 2→420, 3→840 写死；仅 420 有独立定义链 |
| 12 / 60 / 168 | **依赖声明假设**（定义选择：无参数字面 def） | [Foundation.lean:108-119](CSQIT_W1/Foundation.lean#L108-L119) A4_order/A5_order/PSL27_order | 见 §2 独立性论证——**未证且已知不可由现有公理推出**的部分由 §2 承担 |
| 289 = S² | **依赖声明假设**（定义选择） | Foundation:136-139（S := p1+p2+p3+p4，darkEnergyNum := S²） | |
| H₀ = α⁻¹·30/61 ≈ 67.4 | **依赖声明假设**（定义选择；30 与 61 无来源定理） | Foundation:157-162 | 与 PhysicalPredictions 的 203/3 口径冲突（15 号表 4），第二轮处理 |

**总原则**：所有"定理语句里的数值"分两层——**定义选择层**（def/参数固定值，本表标注）与**真推导层**（从定义经已证定理算出：42、105、420 的 lcm 子步、两路 α 公式的代数恒同）。修订后论文（paper_revision）的口径与下表一致。

## §1.5 重复定义收敛：桥接定理清单（第二轮步骤 1，2026-11-04）

三条桥接定理 + 一条命名裁定，全部零 axiom、零 sorry、不改任何现有定义与定理陈述：

| 桥接定理 | 位置 | 陈述 | 证明方式 |
|---|---|---|---|
| `alpha_inv_exact_eq_inverseFineStructure` | [WeaverPopulation.lean:61-62](CSQIT_W1/WeaverPopulation.lean#L61-L62) | `alpha_inv_exact = Foundation.inverseFineStructure` | **`rfl`**（两定义体逐字相同，定义性相等） |
| `closure_exact_eq_totalClosure` | [WeaverPopulation.lean:67-71](CSQIT_W1/WeaverPopulation.lean#L67-L71) | `closure_exact = (Foundation.totalClosure : ℝ)` | `unfold` + `rw [totalClosure_eq_420]` + `norm_num`（lcm 展开非定义性） |
| `ourUniverse_period_eq_totalClosure` | [AlgebraicTimeCircle.lean:159-163](CSQIT_W1/AlgebraicTimeCircle.lean#L159-L163) | `OurUniverse.period = Foundation.totalClosure` | `rw [totalClosure_eq_420]` + `rfl`（结构实例投影定义性归约） |
| `omega_Lambda_eq_darkEnergyNum_ratio` | [PhysicalConnect.lean:74-78](CSQIT_W1/PhysicalConnect.lean#L74-L78) | `omega_Lambda = (darkEnergyNum : ℝ) / (totalClosure : ℝ)` | `rw [darkEnergyNum_eq_289]` + `simp` |

**PhysicalConnect 命名裁定（`omega_Lambda` 不改名）**：实测 [PhysicalConnect.lean:55](CSQIT_W1/PhysicalConnect.lean#L55) 的定义是 `omega_Lambda : ℝ := 289 / (totalClosure : ℝ)`——**分数 289/420 ≈ 0.688，不是裸分子**。15/16 号审计记录的 "omega_Lambda : ℝ := 289" 是简写失真，**该审计条目在此更正**。命名 `omega_Lambda` 对该值语义正确（Ω_Λ 本就是分数），改名为 `darkEnergyNumerator` 反而会制造语义错误，且违背"不要凭空编造分数"的约束。处理方式：保留原名，补充 docstring 澄清"命名指分数整体而非分子"，并建桥接定理把分子 289 接到 `Foundation.darkEnergyNum`（= S² = 17²）。下游引用点 7 处（Main.lean:46、PhysicalConnect 内 6 处）**零改动**，影响定理为零。

**代价登记**：WeaverPopulation.lean 新增 `import CSQIT_W1.Foundation`（原仅 Mathlib 四件），依赖足迹扩大一行；AlgebraicTimeCircle / PhysicalConnect 无新增依赖。

## §2 数值常数的语义独立性论证（"证否"部分）

**形式化锚点（已证）**：[CSQIT_W1/IndependenceCheck.lean](CSQIT_W1/IndependenceCheck.lean)——在同一载体 (M,C)=(ℕ,ℕ) 上构造两个互不相同的 `CompilerAxiom` 实例（compose=加法 vs 左投影），定理 `IndependenceCheck.instances_differ` 已证二者不等。CompilerAxiom 五字段为纯语法等式，同一载体存在不等满足实例 ⇒ **五字段不唯一决定结构**。

**非形式论证（未形式化，标注）**：Foundation.lean 的 A4_order:=12、A5_order:=60、PSL27_order:=168、closure_sequence_extended 的 8/64/840、observerBridge:=250/9 均为**无参数顶层定义**，不在任何 CompilerAxiom 实例的满足条件之内（五字段不含这些常数，也未约束其所在数值结构）。构造反例模型：取任意满足五字段的实例，将上述 def 的数值替换为任意正整数（如 A4_order:=13、A5_order:=61），五字段仍可满足，且下游所有"展开型"定理（totalClosure_eq_420 等）在同步替换后仍成立。因此 **A1–A4 不决定 12/60/168、8/64/840、250/9 的取值**——这些数值的地位是"未证且已知不可由现有公理推出"（其成立性完全来自定义选择，非公理后果）。
**形式化缺口**：上述"替换后仍成立"是元层面的模型构造论证，未在 Lean 内逐值形式化（需参数化 Foundation 的 def 或建平行实例模块）；第二轮评估以参数化 def 的方式形式化。此条**不构成对已证定理的否定**——已证定理的真值不受影响，被证否的只是"从公理推出"的宣称。

## §3 语义妥协清单（集中登记）

- 本轮（第一轮）**零新增妥协**：未修改任何现有定义与定理陈述。
- 存量：ObserverLayering 修复（14 号任务）期间的妥协条目以 14 号修复记录为准；GenerationBridge/TheoryFoundations 未修复，其残缺状态本身就是边界（见文件头）。
- IndependenceCheck.lean 为纯新增检验文件，不含于 lakefile roots，不影响构建。
