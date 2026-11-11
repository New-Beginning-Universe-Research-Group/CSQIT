# BOUNDARIES · v23.0.0 严格化边界清单（集中式）

> 工作区：`D:\CSQIT-v23-fix`。日期：2026-11-04（第一轮；同日第二轮步骤 1/2 追补，见 §1.5、§2.1）。
> 判定四档：**已证** / **依赖声明假设** / **未证且已知不可由现有公理推出** / **无法判定**。
> 硬约束现状（第八轮，2026-11-05）：零 axiom、**构建内零 sorry**（唯一真 sorry 随
> GenerationBridge 墓碑化退役，见 §8）、无新增变体。
> 三个残件现状：ObserverLayering **已修（0 错）**；GenerationBridge **已判定核心命题为假并墓碑化**
> （原文退役至 `.disabled`，§8）；TheoryFoundations **已修注释闭合，作为纯注释模块可编译**（0 定理）。
> 修复细节与语义妥协清单见 `D:\CSQIT历史脉络\14_v23修复记录.md`。

---

## §1 常数地位分类（第一轮 C 项定案）

| 常数 | 归属（四档） | 证据位置 | 说明 |
|---|---|---|---|
| α⁻¹ = 137 + 9/250 | **依赖声明假设**（定义选择） | [Foundation.lean:143-144](CSQIT_W1/Foundation.lean#L143-L144)、[MinimalCost.lean:206-208](CSQIT_W1/MinimalCost.lean#L206-L208)；展开定理 Foundation:165-166、MinimalCost:219-229；一致性 [Declaration.lean:118-135](CSQIT_W1/Declaration.lean#L118-L135) | 公式形式为宣言选择；两模块是同一闭式的两种编码（IndependenceCheck 文件头亦注明）；一致性定理已证 |
| 137.035999206（CODATA） | **依赖声明假设**（经验输入，显式参数） | [ObserverLayering.lean:187-188](CSQIT_W1/ObserverLayering.lean#L187-L188) 定理参数 h_obs | 全库唯一塞入点；与 W1 推导层隔离（定理参数形态），该定理因此为空内容（假设→linarith） |
| observerBridge = 250/9 | **依赖声明假设**（定义选择） | [Foundation.lean:148-149](CSQIT_W1/Foundation.lean#L148-L149)；展开 ObserverLayering:158-161 | p1·p3³/p2² 的字面选择；逐值独立性**已形式化**（第二轮，`observer_bridge_unconstrained`，见 §2.1） |
| 420 | **依赖声明假设**（定义选择；lcm 计算为已证子步） | [Foundation.lean:108-119](CSQIT_W1/Foundation.lean#L108-L119)：三群阶字面 def + totalClosure := lcm(lcm(12,60),168)/2；totalClosure_eq_420（simp+decide）；另路 MinimalCost:169-177 closure_N = 2·e4 | lcm 展开是真推导（两路殊途同归已证）；三群阶本身是自由 def（见 §2） |
| 42 = e1²−e3 = p1·p2·p4 | **已证**（在 e1/e3 定义之上） | [QuantumCorrection.lean:57-61](CSQIT_W1/QuantumCorrection.lean#L57-L61)（经 e1=17、e3=247 中间定理）；e1/e3 定义 MinimalCost:102-112 | 全库少数真推导恒等式之一；"作为量子修正"的解读是 W3 |
| 105 = p2·p3·p4 | **已证**（在 mkBase 定义之上） | [ObserverLayering.lean:59-106](CSQIT_W1/ObserverLayering.lean#L59-L106) alpha_level_n_eq_105、alpha_level_angle、cos_at_alpha_level | 同上 |
| 8 / 64 / 840 | **依赖声明假设**（定义选择：字面模式匹配） | [Foundation.lean:565-569](CSQIT_W1/Foundation.lean#L565-L569) closure_sequence_extended | 0→8, 1→64, 2→420, 3→840 写死；仅 420 有独立定义链 |
| 12 / 60 / 168 | **依赖声明假设**（定义选择：无参数字面 def） | [Foundation.lean:108-119](CSQIT_W1/Foundation.lean#L108-L119) A4_order/A5_order/PSL27_order | 见 §2 独立性论证；逐值独立性**已形式化**（第二轮，`group_orders_unconstrained`，见 §2.1） |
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
**形式化缺口（已闭合，第二轮步骤 2）**：第一轮的"替换后仍成立"是元层面论证；第二轮已在 Lean 内以**平行参数化模型**（[CSQIT_W1/IndependenceCheck.lean](CSQIT_W1/IndependenceCheck.lean) 的 `paramClosure`/`paramBridge`）形式化逐值独立性（精确陈述见 §2.1）。注意：形式化未参数化 Foundation 原定义本身——原 def 保持字面不动，参数化是新建平行模型，并用锚点定理把基准参数接到原 def。此条**不构成对已证定理的否定**——已证定理的真值不受影响，被证否的只是"从公理推出"的宣称。

### §2.1 逐值独立性的精确陈述（第二轮步骤 2，已形式化，实测 0 错）

两条独立性定理均为合取形式：「五字段公理对任意参数取值可满足（同一实例）∧ 两个不同参数给出不同模型值」：

1. **`group_orders_unconstrained`（12/60/168 → 420）**：
   `(∀ g4 g5 g7 : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧ paramClosure 12 60 168 ≠ paramClosure 13 60 168`
   其中 `paramClosure g4 g5 g7 := Nat.lcm (Nat.lcm g4 g5) g7 / 2`。锚点定理 `paramClosure_matches_totalClosure`：基准参数 (12,60,168) 处与 `Foundation.totalClosure` 相符（decide）；换参 (13,60,168) 给出 5460（`paramClosure_13_60_168_eq_5460`，decide）。
2. **`observer_bridge_unconstrained`（250/9）**：
   `(∀ a b c : ℕ, Nonempty (CompilerAxiom ℕ ℕ)) ∧ paramBridge 2 3 5 ≠ paramBridge 2 3 7`
   其中 `paramBridge a b c := a·c³/b² (ℚ)`。基准 (2,3,5) 精确再现 `Foundation.observerBridge` 的字面 250/9（`paramBridge_2_3_5_eq_250_9`，norm_num）；换参 (2,3,7) 给出 686/9（`paramBridge_2_3_7_eq_686_9`，norm_num）。

**精确限定（定理 docstring 与本节均写明，不夸大）**：定理陈述的是「在现有公理结构（CompilerAxiom 五字段）下，该常数取值是定义选择；任何"由公理推出该值"的主张不成立」。**不**宣称物理取值任意——物理正确性另有其来源（声明假设，见 §1）。未形式化的残余：8/64/840 的逐值独立性仍为非形式论证（同为无参数顶层 def，论证方式与 §2 相同）；Foundation 原 def 未参数化（采用平行模型策略）。

## §3 语义妥协清单（集中登记）

- 第一轮与第二轮均**零新增妥协**：未修改任何现有定义与定理陈述。第二轮的改动仅为：新增桥接定理（§1.5）、新增 docstring 澄清（PhysicalConnect omega_Lambda）、新增平行参数化模型与独立性定理（§2.1）、WeaverPopulation 新增一行 import（§1.5 代价登记）。
- **第三轮（2026-11-04）亦零新增妥协**：改动仅为 IndependenceCheck.lean 的新增小节（任务 A/B/C/D）、新增 DETERMINACY.md、新增一行 import `CSQIT_W1.MinimalCost`。现有定义与定理陈述零改动；零新增 axiom、零 sorry。GenerationBridge:1427 的唯一真 sorry 未触碰。
- **第四轮（2026-11-04）亦零新增妥协**：改动仅为 IndependenceCheck.lean 的第四轮任务 A/B/C/D 新增小节、BOUNDARIES.md/DETERMINACY.md 的第四轮条目。现有定义与定理陈述零改动；零新增 axiom、零 sorry。GB 的唯一真 sorry（:1427）未触碰；GB 本轮完全未碰。
- **第五轮（2026-11-05）亦零新增妥协**：改动仅为 IndependenceCheck.lean 的新增第五轮小节（最小素数解定理）、新增两行 import（Mathlib.Data.Nat.Prime.Basic、Mathlib.Tactic.IntervalCases）、两文档第五轮条目。现有定义与定理陈述零改动；零新增 axiom、零 sorry。GB 未碰。
- **第六轮（2026-11-05）亦零新增妥协**：改动仅为 IndependenceCheck.lean 的新增第六轮小节（宇宙层级性：不可无限分解 + 原子层固定 + 层级组成性/分离性）、新增一行 import（Mathlib.Data.Nat.Factors）、两文档第六轮条目。现有定义与定理陈述零改动；零新增 axiom、零 sorry。GB 未碰。
- **第七轮（2026-11-05）亦零新增妥协**：改动仅为新增纯审计文件 [CSQIT_W1/AxiomAudit.lean](CSQIT_W1/AxiomAudit.lean)（52 条 `#print axioms`，实测 0 error、0 sorryAx，公理集仅 propext/Classical.choice/Quot.sound）、新增总收敛文档 [LAWS.md](LAWS.md)（定律总表，按定律层/子步/选择/诠释四层如实登记）。现有定义与定理陈述零改动；零新增 axiom、零 sorry。GB 未碰。AxiomAudit.lean 与 IndependenceCheck.lean 同为纯检验文件，不含于 lakefile roots，不影响构建；审计前需手动为其依赖的四个检验文件生成 olean（`lake env lean -o ...`，见第七轮执行记录）。
- 存量：ObserverLayering 修复（14 号任务）期间的妥协条目以 14 号修复记录为准；GenerationBridge/TheoryFoundations 未修复，其残缺状态本身就是边界（见文件头）。
- IndependenceCheck.lean 为纯新增检验文件，不含于 lakefile roots，不影响构建。

## §4 第三轮：决定性图谱与必要性测试（2026-11-04）

### §4.1 字段核实（任务 A 第 1 项——本轮最重要的一条）

**核实结论：`closure` / 桥接值不出现在 CompilerAxiom 五字段里。**
五字段（compose/assoc/input/compose_input/input_nodup）的类型与陈述
不含任何数值常数，也不引用 Foundation 的 totalClosure /
observerBridge / inverseFineStructure / p1–p4。形式化核实：存在两个
模型五字段逐字相同（rfl）而承载值不同——若值是字段的函数，这不可能。
自由参数论证（§2、§2.1）的前提成立。

### §4.2 强独立性陈述（任务 A 第 2 项——取代 §2.1 合取式的强形式）

新机制（IndependenceCheck 第三轮任务 A 节）：
`FieldValueModel V := Σ _ : CompilerAxiom ℕ ℕ, V` + 通用引理
**`no_determiner`**：若模型族内字段相同而值不同，则不存在
f : CompilerAxiom ℕ ℕ → V 使 f(字段)=值对族内每个模型成立。
这是「该值不是五字段的任何函数」的精确 Lean 形式，严格强于 §2.1
的合取式（合取式只给两值不同；本形式排除一切同字段决定函数）。
实例化定理：closure_not_determined_by_fields、
order12/60/168_not_determined_by_fields、
bridge_not_determined_by_fields、alpha_inv_not_determined_by_fields、
level64_not_determined_by_fields、hubble_not_determined_by_fields。

### §4.3 决定性图谱（任务 B）

14 个量逐一定档（Forced/Free/External，一量一档）+ 每档配定理，
见 [DETERMINACY.md](DETERMINACY.md)。新增 Forced 档唯一性定理 7 条、
External 档定理 1 条。**未形式化登记**：Ω_Λ 的物理诠释（"289/420
即暗能量密度占比"）不进档位；α⁻¹ 编码值定 Free 档
（公式与基底均为定义选择），其物理对应以 CODATA 定理前提出现
（External 证据类型 (b)）。

### §4.4 必要性测试（任务 C——证否边界）

| 假设 | 反模型 | 结果 | 证明什么 / 不证明什么 |
|---|---|---|---|
| 素基底 {2,3,5,7} | altBase = (2,3,5,9)（WeavingBase 只要求正性，合法） | 42 失效（52≠42）且恒等式 e₁²−e₃=p₁p₂p₄ 失效（52≠54） | 证明：42-定理与"恒等式"依赖基底取值（后者是 {2,3,5,7} 上的数值事实，非一般代数律）。不证明：基底必须是前四素数 |
| lcm 闭包规则 "/2" | 规则换 "/3" | 280 ≠ 420 | 证明：420 依赖 "/2" 选择（不冗余）。不证明："/2" 正确或唯一合理 |
| （部分冗余，真结果）基底元素 12 | 从闭包基中去掉 12 | 值不变：lcm(60,168) = lcm(12,60,168) = 840 | 证明：A4_order 对 420/840 取值无贡献。不证明：12 在框架其他处冗余 |
| 群阶取值（联动 Ω-和） | 群阶 (13,60,168) → 闭包值 5460 | Ω-和 = 420/5460 = 1/13 ≠ 1 | 证明：cosmic_sum_eq_one 是数值巧合（20+111+289=420），非守恒原理推论。不证明：群阶必须取 12/60/168 |

### §4.5 通用结构层（任务 D）

`ClosureSystem`（basis : List ℕ, divisor : ℕ, 正性）+ `eval`：
物理无关的闭包抽象。通用引理：eval_determined（定义层面唯一性，rfl）、
eval_cons（头部一致性，rfl）。具体判定：eval_anti_mono_concrete
（除数单调，**一般形式未证明——如实登记，不虚报**）；
最小基四条判定 + 打包定理 canonicalClosure_minimal_basis：
{60,168} 是 420 的最小子基（去 12 值不变，去 60/168 值变）。

**第四轮更新**：上述"一般形式未证明"的欠账已闭合，见 §5.4。

---

## §5 第四轮：把数值巧合变成可检验陈述（2026-11-04）

四条任务全部落地，零新增 axiom、零 sorry、零改动现有定理。
新增结论集中在 IndependenceCheck.lean 第四轮小节。

### §5.1 任务 A：基底分类（SatisfiesQ）

谓词 `SatisfiesQ (a b c d : ℕ) : Prop := e₁² − e₃ = a·b·d`
（e₁/e₃ 为对称多项式；四元正基底，元素不要求互异——沿用 WeavingBase 正性）。

**核心发现：{2,3,5,7} 不是唯一解，全局解集不有限。**

- **有限枚举（范围写明，decide 只用于有限可判定命题）**：
  `solsUpTo 12 = 36 解`（`solsUpTo_12_eq`，逐字面量列表，decide），
  分 7 个多重集族：
  {1,3,11,12}、**{2,3,5,7}（原基底）**、{2,3,5,10}、{2,3,6,7}、
  {2,3,7,12}、{1,2,9,9}、{2,4,4,6}
  （前 5 族 c 分量为排列轴，各 6 个有序解；后 2 族有重复元素，各 3 个）。
  每族代表点单列定理（sat_family_* 系列，norm_num）。
- **边界证明（真证明，非枚举）**：ℤ 上二次刻画
  `quad_char_int`：SatisfiesQ ↔ a² + M = K·a，其中
  K = bc+2bd+cd−2(b+c+d)（两根和）、M = (b+c+d)²−bcd（两根积）。
  ① **韦达配对** `vieta_partner`：任一解 a ↦ K−a 仍是解——
  由此构造范围外解实例 (17,2,7,3)、(60,3,5,7)、(42,2,5,7)
  （`sols_outside_range_*` 三条），**证得全局解集不有限**
  （(2,3,5,7)→(2,3,5,10)→(87,3,5,10)→(87,3,5,772) 无穷链）。
  ② **根界** `a_le_abs_K_plus_abs_M`：固定 b,c,d 时
  a ≤ |K|+|M|（a>K 时由 −M = a(a−K) ≥ a 反证）——
  即对固定 (b,c,d) 解 a 有限，但全体 (b,c,d) 上无全局阈值。
- **唯一性裁定**：{2,3,5,7} 在 [1,12]⁴ 内不唯一（还有 6 个伴随族），
  全局更不唯一（Vieta 无穷链）。如实报告，不为好看隐去。
- **第三轮遗留顺带查证（有限范围）**：弱化谓词
  `SatisfiesAnyQ`（e₁²−e₃ = 四个三元乘积之一）在 [1,12]⁴ 内
  144 解（`solsAnyUpTo_12_count`，decide 计数）。
  **完整列表与族结构未做，如实登记**（只报计数，不虚报分类）。
- **docstring 限定**：本节证明的是"数值关系在何种基底上成立"，
  **不证明基底选择本身有来源**（{2,3,5,7} 的选取仍是定义选择）。

### §5.2 任务 B：Ω 和 = 1 的充要条件

- **分子固定时等价成立**：`altOmegaSum_eq_one_iff (N) (hN : 0 < N) :
  altOmegaSum N = 1 ↔ N = 420`，底层泛用引理
  `frac_sum_eq_one_iff (a b c N) (hN : 0 < N) :
  (a/N+b/N+c/N : ℚ) = 1 ↔ N = a+b+c`。
  即：在分子 (20,111,289)（由基底与 ω 公式决定）固定的前提下，
  "Ω-和 = 1" 与 "闭包值 = 分子和 420" 等价。
- **跨分子族反例（如实给出）**：`omega_sum_one_with_N_ne_420`：
  (1/3+1/3+1/3 : ℚ) = 1 且 3 ≠ 420——"和 = 1" 单独不刻画 420；
  等价必须在分子固定（或至少分子和固定）的前提下陈述。
- **对接锚点**：`altOmegaSum 420 = 1`（norm_num），与
  PhysicalConnect.cosmic_sum_eq_one 的 ℚ 层相符（后者在 ℝ 上，
  分子由 omega_b/omega_DM/omega_Lambda 定义给出 20/111/289）。
- **定性**：等价成立但其内容是"分子和 = 420 ↔ N = 420"的具体化——
  把第三轮"数值巧合（20+111+289=420）"升级为一条形式化的
  可检验陈述（iff 定理），而非守恒原理推论。

### §5.3 任务 C：整除单调一般形式（第三轮欠账闭合）

`nat_div_div_dvd (d₁ d₂ L : ℕ) (h₁ : d₁ ∣ d₂) (h₂ : d₂ ∣ L) :
L / d₂ ∣ L / d₁`——对一切自然数成立，**无需正性假设**
（d₁=0 时 h₁ 强制 d₂=0、h₂ 强制 L=0，0/0=0 整除 0/0=0，退化但真）。
证明：obtain 展开整除为乘法，`Nat.mul_div_cancel_left` 两次。
带正性推论 `nat_div_div_dvd_corollary`（L ≠ 0 时再加
L/d₂ ≤ L/d₁，用 Nat.div_le_div_left）。
第三轮 eval_anti_mono_concrete docstring 中"一般形式未证明"已更新指向本定理。

### §5.4 任务 D：通用层两条非平凡引理

- **D1 `ClosureSystem.eval_mono_cons`（基底扩张单调）**：
  x > 0 时 cs.eval ≤ (x::cs.basis).eval。
  证明：fold ∣ lcm x fold（Nat.dvd_lcm_right）且 x > 0 保证
  lcm > 0（x ∣ lcm，Nat.dvd_lcm_left + Nat.le_of_dvd）→
  fold ≤ lcm → 除法对被除数保序（Nat.div_le_div_right）。
  **前提如实写明：x = 0 时结论失效**（lcm 0 fold = 0 会减小闭包值）。
- **D2 `ClosureSystem.eval_anti_mono_divisor`（除数反单调一般形式）**：
  divisor ∣ d ∣ 基底 lcm 时 (basis, d).eval ∣ (basis, divisor).eval，
  直接消费 nat_div_div_dvd。**前提如实写明：需 d 整除基底 lcm**
  （不整除时结论不成立：840/9 = 93 ∤ 840/3 = 280 反例登记）。
  具体回放 `eval_anti_mono_divisor_canonical`：840/6 = 140 ∣ 840/2 = 420。

---

## §6 第五轮：最小素数解——基元选择原理的形式化（2026-11-05）

**重心修正（用户指出）**：第四轮把"{2,3,5,7} 不是唯一解"当结论重点，
但唯一性从来不是正确的问法——物理上要的是**基元的选择原理**。
(2,3,5,7) 是最小素数解，宇宙的基本构成由"取最小素数解"刻画。
本轮把这句话形式化为定理。

### §6.1 全局定理：素数解的字典序最小性（真证明，无范围限制）

`prime_solution_lex_min`：全素数四元组满足 SatisfiesQ 时，
它等于 (2,3,5,7) 或字典序严格大于 (2,3,5,7)。
结合 `sat_family_2_3_5_7`（(2,3,5,7) 本身是解）：
**(2,3,5,7) 是 42-关系在素数基底类中的字典序最小解**。

证明方式：**逐槽位排除 + 二次方程矛盾法**（不等式论证，非枚举）：

| 情形 | 定理 | 矛盾机制 |
|---|---|---|
| a=b=2 | `no_sol_22`（无需素性，任意 c,d） | c²+d²+4c+16 = 2cd 与 c²+d² ≥ 2cd（(c−d)²≥0）矛盾 |
| a=2,b=3,c=2 | `no_sol_232` | d²+37 = 8d ⟹ d ≤ 8（d≥9 时 d²>8d），素数 d∈{2,3,5,7} 逐一排除 |
| a=2,b=3,c=3 | `no_sol_233` | d²+46 = 11d ⟹ d ≤ 11，素数 d∈{2,3,5,7,11} 逐一排除 |
| a=2,b=3,c=5,d<7 | `no_sol_235_small` | 素数 d∈{2,3,5} 逐一排除（d=7 正是原基底） |

其中逐一排除是对有限可判定命题的 decide（范围在定理名与陈述中写明），
二次方程与不等式部分均为真证明。**全局成立，无 [1,N]⁴ 范围限制**。

### §6.2 范围定理：[1,12]⁴ 内全素数解恰为六排列

`primeSolsUpTo_12_eq`（decide，范围写明）：范围内全素数解
**恰好**是 {2,3,5,7} 的六个排列（c 槽固定为 5，因 RHS = p₁p₂p₄ 排除 c 槽）。
与第四轮 36 解对照：其余 30 个解全部含合数或 1。

### §6.3 WeavingBase 衔接与打包

- `satisfiesQ_iff_weaving`：SatisfiesQ ↔ WeavingBase 上
  e₁²−e₃ = p₁p₂p₄（基底正性下 ℕ 减法无损）。
- `mkBase_is_min_prime_solution`（打包）：mkBase = (2,3,5,7) 满足
  42-关系，且任何满足关系的全素数 WeavingBase 字典序 ≥ 它。
  **基元 = 最小素数解，一个可检验的数学陈述。**

### §6.4 如实登记（不虚报）

- **全素数解的全局唯一性未证**：只证最小性 + [1,12]⁴ 内唯一性；
  范围外是否存在其他全素数解未排除（韦达配对不保素性，
  但也未证范围外无素数解）。
- **"宇宙必然取最小素数解"未形式化**：选择原理本身是诠释/声明假设，
  进 DETERMINACY 假设清单（第 6 条）。本定理证明的是：
  若接受该原理，则基元输出唯一且为 (2,3,5,7)。
- 最小性刻画把基底从"纯定义选择"升级为"定义选择 + 可检验数学刻画"，
  **不是**必然性证明。

## §7 第六轮：宇宙层级性——不可无限分解与层级决定性（2026-11-05）

命题（用户理论）：宇宙是层级的；不可无限分解；基础层级规律固定、基本；
越往上累积越体现集合整体性，个体仍遵循基本律，基本律对集合/全集影响变小，
集合层有另一层规律。本轮把可检验部分形式化（IndependenceCheck 第六轮节）。

### §7.1 已证部分（真证明，全局无范围）

- **不可无限分解** `no_infinite_decomposition`：无穷真因子分解链不存在——
  f 0 ≥ 2 且每步取更小的非平凡因子（≥2）时矛盾（归纳 f i + i ≤ f 0）。
  ℕ 分解结构良基，链长 ≤ f 0 − 1。
- **原子可达** `exists_prime_factor_ge2`：每个 ≥2 的数都有素因子（p ∣ n, p ≤ n）。
- **原子层固定** `prime_factorization_unique`：素分解在置换意义下唯一
  （FTA；Mathlib `Nat.primeFactorsList_unique` 显式重述）——
  分解结果不依赖分解路径。
- **基础层落在原子层**：`prime_lt_7`（7 之下素数恰为 2,3,5）、
  `mkBase_slots_are_atoms`（(2,3,5,7) 四槽位全是原子）；
  结合第五轮 `prime_solution_lex_min`（素数基底类的最小解）。
- **层级组成性（集合整体性）** `tower_determined_by_individuals`：
  个体 (p₁..p₄) → 集合 (e₁..e₄, A₄/A₅/PSL 群阶) → 全集 closure_N，
  个体分量相同 ⇒ 所有层量相同——上层量 = 下层量的函数。
  个体仍守基本律：`satisfiesQ_iff_weaving`（第五轮）。
- **向上累积（实例）** `closure_tower_accumulates`：8 < 64 < 420 < 840
  （复用 Foundation.closure_sequence_extended_values、totalClosure_eq_420）。
- **层级分离（打包）** `hierarchy_picture`：不可无限分解 ∧ 原子层固定(FTA)
  ∧ 基本公理不直接决定全集层闭包值（复用第三轮
  `closure_not_determined_by_fields`）——"集合层的规律是另一层的规律"。

### §7.2 如实登记（不虚报）

- **"物理宇宙不可无限分解"未证**：已证的是形式模型（ℕ 分解结构）内的
  良基性；模型 → 物理宇宙的映射是诠释假设（DETERMINACY 假设 7）。
- **"基本律影响递减"未定量形式化**：已形式化的是定性分离——组成性
  （上层 = 下层量的函数）+ 分离性（全集层值不被基本公理直接决定）。
  "影响度量随层级递减"未定义、未证。
- **"基础规律最高级"不形式化**：诠释层语词。
- 新增 import：`Mathlib.Data.Nat.Factors`（primeFactorsList / FTA）。

---

## §8 第八轮：GenerationBridge 判定与降级（2026-11-05）

本节单列，回答"GB 去留"。判定标准沿用四档：已证 / 依赖声明假设 /
未证且已知不可由现有公理推出 / 无法判定。**结论：其核心命题为假，
归入"已证否"（第四档之外新增的证否类别，不冒充尚未判定）。**

### §8.1 判定命题

原文（GB v17.0.0，唯一真 sorry 所在）：
`curvature_energy_strict_decreasing : StrictAnti (fun n => curvature_energy n _)`
——声称 `curvature_energy` 在全部 `n` 上严格递减。

定义（[AlgebraicTimeCircle.lean](CSQIT_W1/AlgebraicTimeCircle.lean)）：
`curvature_energy n = C · (8/n)^(¼·log₂(n/8))`，`C = 20/9 + 610/5`。
这是**以 n = 8 为峰值的对数正态型函数**：n < 8 递增、n > 8 递减。

### §8.2 判定依据（已证否，形式化）

**反例（具体数值）**：`n = 1` 与 `n = 8`（`1 < 8`），但
`f(1) = C·8^(-3/4) ≈ 0.2102·C < C = f(8)`。
即 f 在 [1,8] 段**递增**，与"全定义域严格递减"矛盾。

形式化证否（零 sorry、零新增 axiom）：
[CSQIT_W1/CurvatureEnergyRefutation.lean](CSQIT_W1/CurvatureEnergyRefutation.lean)：

| 定理 | 内容 |
|---|---|
| `ce_eight` | `f(8) = C`（峰值） |
| `ce_one` | `f(1) = C·8^(¼·log₂(1/8))` |
| `rpow_eighth_lt_one` | `8^(-3/4) < 1`（log₂(1/8) = −3 < 0，指数为负，底 > 1） |
| `curvature_energy_not_strict_decreasing` | **否定**"∀ a<b, f(b)<f(a)" |
| `curvature_energy_counterexample` | 存在 a=1 < b=8 且 f(a) < f(b) |

补充：原陈述写作 `fun n => curvature_energy n (by omega)`——该 lambda 在
`n = 0` 处无法通过类型检查（缺 `0 < n` 前提），本身即是未经形式化审视的痕迹。
本文件证否其可类型化的最强形式（对全部 `a,b > 0, a < b` 的反单调）。

### §8.3 处理方式：墓碑模块（不写定理）

- 原 1948 行文件移入 `CSQIT_W1/GenerationBridge_legacy.lean.disabled`
  （扩展名非 `.lean`，Lake 不识别、不参与构建；git 历史完整保留）。
- 新建 [CSQIT_W1/GenerationBridge.lean](CSQIT_W1/GenerationBridge.lean) 墓碑：
  文件头写明判定与依据，仅保留原 §1–§2 中**实测可编译**的纯数论事实
  （`A4/A5/PSL27_order_decompose`、`hurwitzOrders`、
  `hurwitz_orders_eq_base_subset`），其余内容全部退役。
- **不**为假命题写任何定理；不为它保留 sorry。
- 全库唯一真 sorry（原 GB:1427）随之退役；**当前构建内模块零 sorry**。

### §8.4 论文修订建议（与 §7 衔接）

1. **删除/改写** `curvature_energy_strict_decreasing` 的"严格递减"宣称。
   若论文需要该性质，唯一可辩护的表述是
   **"n ≥ 8 上严格递减"**（单调性方向在 n>8 成立，但本库尚未形式化此半轴命题；
   在形式化之前只能标"未验证"）。
2. **§7 的层级宣称不受影响**：§7 的"不可无限分解/原子层/层级组成性"
   不依赖 GB 的 curvature 断言，仍成立。
   但若论文用"curvature 能量逐层递减"来论证"层级能量递减"或
   "基础规律影响递减"，该论证链**失效**——因为其前提（全定义域递减）已证否。
   建议改为引用 §7.2 已登记的定性结果（组成性 + 分离性），
   并明确"影响递减"仍是未定量的诠释。
3. **GB 其余桥接/校准断言**（能标演化、观察者校准等）随原文退役，
   一律按"未验证/已退役"处理，不得再作为论文证据引用；
   若需恢复，须逐个重新形式化，不得缝补残骸。

### §8.5 与前轮结论的衔接（需修正处）

- **第七轮 LAWS.md D4** 原表述"（2,3,5,7）是素数基底类的字典序最小解"
  易被读成"唯一最小解"。第八轮已校准为：
  **"字典序最小解；最小 ≠ 唯一；全局素数类唯一性未证"**（LAWS.md 已改）。
  第四/五轮 BOUNDARIES §5.1、§6.4 的"全局唯一性未证"表述正确，无需修正。
- 第六轮 §7 未使用 GB 定理，无依赖，不需修正。
- **新增 import/构建影响**：GB 不再是任何模块的依赖（实测全库无
  `import CSQIT_W1.GenerationBridge`）；墓碑模块仅 import `MinimalCost`。

---

## §9 第八轮：全量构建验收（2026-11-05）

### §9.1 构建方式与结果

- `lakefile.lean` 的 `roots` 已扩展到全部模块；命令：`lake build`（wsl Ubuntu 24.04，
  Lean v4.29.0-rc6，Mathlib @ 6fc4d4f8）。
- **结果：Build completed successfully（2100 jobs），32/32 模块通过，0 失败、0 error。**
- 完整日志：`C:\Users\DELL\AppData\Local\Temp\build_full.txt`（第一次全量，2099 jobs）
  与增量复核（2100 jobs，新增 SolsAnyFamilies）。

### §9.2 模块清单（32 个，全部生成 olean）

Foundation、GroupTheoreticOrigin、MinimalCost、AttractorPrototype、PhysicalPredictions、
CompilerAxioms、CoreCollapse、AxiomIndependence、AxiomDerivation、QuantumCorrection、
ObserverLayering、PhysicalConnect、WeaverPopulation、AlgebraicTimeCircle、
GenerationBridge（墓碑）、TheoryFoundations（纯注释）、SequenceStructure、TwoAdicStructure、
TopologicalTime、QuantumTimeCircle、TwoAspect、TwoAspectNoFinite、CrossConsistency、
Declaration、AxionDarkEnergy、GravitationalAnomaly、CSQITWeaver、Main、
IndependenceCheck、SolsAnyFamilies、CurvatureEnergyRefutation、AxiomAudit。

### §9.3 失败清单与排除项（"每个红都有据可查"）

| 项 | 状态 | 归因 / 依据 |
|---|---|---|
| 全部 32 个 roots | **通过** | 本次全量实测 0 error；警告仅为未使用 tactic 等风格提示，不影响正确性 |
| `GenerationBridge_legacy.lean.disabled` | **排除** | 原 GB 1948 行残骸：注释失衡 + 30+ 硬错 + 从未编译；扩展名非 `.lean`，Lake 不识别（§8） |
| `CSQIT_W1.GenerationBridge`（墓碑） | **通过** | 仅保留实测可编译的 4 条纯数论事实（§8.3） |
| `CSQIT_W1.TheoryFoundations` | **通过** | 第八轮修复：补齐 3 个缺失的注释闭合符并去除首行 BOM；纯注释模块，0 定理 |
| 原 GB:1427 唯一真 sorry | **已退役** | 随 GB 墓碑化移出构建；构建内零 sorry（§8.3） |

### §9.4 依赖环境说明

- Mathlib 预构建依赖（batteries 等）不计入本项目模块统计；构建耗时主要在
  Foundation/IndependenceCheck（约 3–5 分钟级），其余为秒到分钟级。
- 无网络依赖：Mathlib 已在 `.lake/packages` 内。

### §9.5 任务 4 登记：144 个 SatisfiesAnyQ 解的族结构

- 新增 [CSQIT_W1/SolsAnyFamilies.lean](CSQIT_W1/SolsAnyFamilies.lean)（已入 roots，构建通过）。
- **结论**：[1,12]⁴ 内 144 个 SatisfiesAnyQ 解的族集合为 7 个多重集族
  {1,2,9,9}、{1,3,11,12}、{2,3,5,7}、{2,3,5,10}、{2,3,6,7}、{2,3,7,12}、{2,4,4,6}
  ——与第四轮 SatisfiesQ（36 解）的 7 族**完全相同**。
- **逐族计数（编译期 `#eval` 实测）**：12、24、24、24、24、24、12（合计 144）。
- **证据等级（如实登记）**：这是**编译期计算 + 独立枚举复核**，
  **不是** Lean 定理——`decide` 对排序/去重层归约超时（>570 s 实测）。
  改用 `native_decide` 会引入不可审计的 `Lean.ofReduceBool`，
  违背零新增 axiom 约束，故放弃；本条目标注为"计算证据，未形式化"。

---

## §10 第十一轮：V1（第一代 operad 理论）与 v23 对照深挖（2026-11-06）

### §10.1 对照与深挖目标（见 `D:\CSQIT历史脉络\21_第一代理论结构清点.md`、`22_V1与v23对照.md`）

对 V1 五条公理（A1 全息涌现、A2 RG 流、A3 因果偏序、A4 作用量 e^{iS}、
A5 测度刚性）与 v23 结构做逐行对照，挑出可形式化目标 G1–G5。

### §10.2 已落地成果（G1–G4，零新增 axiom、零 sorry）

**模块位置**：`CSQIT_V1Bridge/`（独立目录，不碰 CSQIT_W1 / CSQIT_Enhanced）。

| 目标 | 定理 | 档位 | 说明 |
|---|---|---|---|
| G1 因果偏序导出 | `no_uniform_compatible_order` | **已证（否定）** | 不存在对所有 CompilerAxiom 模型都成立的相容严格偏序 |
| G1 条件构造 | `conditional_order` | **依赖声明假设**（无右单位元模型类） | `α ≺ β := ∃ γ, β = α∘γ ∧ β ≠ α` 是严格偏序且与 compose 相容 |
| G2 不动点 | `no_uniform_fixed_point` + `fixed_point_unique` | **已证（否定存在）+ 已证（唯一性）** | 均匀不动点不存在；若存在则唯一 |
| G3 Cantor 反例 | `cantor_counterexample` | **已证（反例）** | V7 A2「自生成满射」按字面为假 |
| G4 作用量导出 | `actionPhase` + 加法性/单射/重构三定理 | **已证** | `S : C → Real.Angle` 由 `amplitude` 唯一导出，`S(α∘β)=S(α)+S(β)` |

### §10.3 新增：V1 因果-振幅独立结构层（回答用户重点问题 #2）

**模块**：`CSQIT_V1Bridge/CausalAmplitudeLayer.lean`（本轮新增，已入 lakefile roots）。

**问题**：V1 的因果性（A3）与振幅层（A4）能否作为独立结构层架在 v23 之上？

**结论（四档）**：

| 子问题 | 档位 | 依据 |
|---|---|---|
| 振幅层 S 可由 AxiomC 导出 | **已证（A）** | G4，零新增公设 |
| 因果偏序可由现有结构均匀导出 | **未证且已知不可由现有公理推出（D 的条件形式）** | G1 no-go；无右单位元模型上可构造（B） |
| 二者组合为独立层 | **依赖声明假设（B）** | 无右单位元模型类上可构造（`layer_constructible_on_no_right_id`）；不可均匀构造（`no_layer_on_trivial`） |

**核心结构** `V1CausalAmplitudeLayer`：架在 `[AxiomA M C] + [AxiomC M C]` 之上，
字段 `causalOrder`（严格偏序 + 与 compose 相容）+ `phase_compat`
（`α ≺ β ∧ β = α∘γ ⇒ S(γ) ≠ 0`）。不修改任何既有字段。

**关键引理**：
- `phase_zero_implies_right_id`：`S(γ)=0 ⇒ amplitude γ=1 ⇒ γ 是右单位元`（由 `amplitude_injective`）。
- `no_right_id_implies_all_phases_nonzero`：无右单位元模型上所有相位非零。
- `no_layer_when_idempotent`：含幂等元（`∃ α, α∘α=α`）的模型上不存在层。
- `no_layer_on_trivial`：退化模型（Unit）上不存在层 ⇒ 无均匀构造。

**判定要点**：
- 不属 C 档：层的全部字段都从 AxiomA+AxiomC 构造（序来自 compose 可达性，相位来自 amplitude），无需新增公设。
- 不属 A 档：不能对所有模型均匀构造（幂等元模型是障碍）。
- Fin 7 共存见证：Enhanced 的 fin7Model 中 output=id、amplitude=7 次单位根、
  标准因果序同时非平凡——但该序是 AxiomB' 外加字段，不是从 AxiomA+AxiomC 导出的。

### §10.4 构建验收

- `lake build`（WSL Ubuntu 24.04，Lean v4.29.0-rc6）：**Build completed successfully（2234 jobs）**，
  33/33 模块通过，0 失败、0 error。
- 新增模块 `CSQIT_V1Bridge.CausalAmplitudeLayer` 编译耗时 276s。
- 零新增 axiom、零 sorry；未修改 CSQIT_W1 / CSQIT_Enhanced 现有文件。

## §11 第十二轮：因果-振幅层的收口与非空洞性（2026-11-07）

承接 `D:\CSQIT历史脉络\23_路径结论.md` §3 与 §7 的剩余缺口。上一轮把
因果层精确刻画为 `Nonempty layer ↔ 无右作用元`（G6），并证明有限载体
不可能承载该层（G7），但留下两个问题：

1. G7 只给必要性。若「无限 + 无右作用元 + 振幅单射」本身不相容，
   则条件层就是空条件，G6 的等价会退化为空洞真理。
2. 22 号 §7 把 G4 登记为「生成元覆盖下唯一（相差常数 c）」，
   但生成元假设并非必要。

本轮新增 `CSQIT_V1Bridge/LayerWitness.lean`（独立模块，不动既有文件），
完成以下四条。

### §11.1 G8：非空洞见证（A 档，存在性）

在具体模型上同时验证 AxiomA、AxiomC 与层存在性：

- 载体 `C = ℕ`，`compose a b = a + b + 1`。
- 振幅 `amplitude n = exp(i(n+1)·π√2)`（`Circle.exp`，单位模、乘法性）。
- 无右作用元：`a + b + 1 ≠ a`。
- 振幅单射：`Circle.exp_eq_exp` 给出 `(a-b)·π√2 = m·2π`；约去 π
  得 `(a-b)·√2 = 2m`；若 `m ≠ 0` 则 `√2` 为有理数，与
  `irrational_sqrt_two` 矛盾；故 `m = 0`、`a = b`。

由此 `Nonempty (V1CausalAmplitudeLayer (M := ℕ) (C := ℕ))`
（`witness_layer_nonempty`）。**G7 的必要性条件因而非空**：层不要求
退化振幅，也不依赖外加的因果序；「必须无限」是实质限制，而不是
矛盾条件的伪装。同时 `witness_amplitude_zero_ne_one` 确认振幅非平凡。

### §11.2 G9：可达序的最小性（A 档）

`reachable_subset_of_compatible`：对任意 `CompilerAxiom` 模型与任意
相容严格偏序 `r`，若 `β = α∘γ ∧ β ≠ α`，则 `r α β`。即 G1 条件构造
的可达序是所有相容严格偏序中**最小**的一个。这条不需要「无右作用元」
假设，把 G1′ 从「给出一个序」升级为「给出典范最小序」；
层版本为 `layer_reachable_subset`。

### §11.3 G10：G4 唯一性缺口关闭（A 档，强于原计划）

`actionPhase_unique`：任意 `S : C → Real.Angle`，只要它重构出与
`actionPhase` 相同的振幅，就逐点等于 `actionPhase`。证明只用
`Real.Angle.toCircle` 单射，**不需要 S 的加法性，也不需要生成元覆盖**。
因此 22 号 §7 的「相差常数 c」实际是 `c = 0`：一旦要求重构同一个
amplitude，唯一性是无条件的。

### §11.4 G11：五字段下不动点唯一性同样不成立（A 档，否定）

`no_uniform_fixed_point_unique_five`：`CompilerAxiom` 不保证自指不动点
唯一。反例仍是左投影模型（`compose a b = a`），每个 α 都是不动点。
这与 G2 的「均匀存在性不可导」互补：V1「存在且唯一」的两半各有独立
来源——唯一性来自 `AxiomC.amplitude_injective`（见
`weave_fixed_point_unique`），存在性需要收缩/完备结构。五字段单独
不提供任何一半。

### §11.5 四档汇总

| 目标 | 定理 | 档位 | 结论 |
|---|---|---|---|
| G8 层非空洞 | `witness_layer_nonempty` + `witness_no_right_id` | **A** | 存在具体无限模型承载层，振幅非平凡且单射 |
| G8 振幅非平凡 | `witness_amplitude_zero_ne_one` | **A** | `amplitude 0 = exp(iπ√2) ≠ 1` |
| G9 可达序最小性 | `reachable_subset_of_compatible` / `layer_reachable_subset` | **A** | 任何相容序都包含可达关系 |
| G10 作用量唯一 | `actionPhase_unique` | **A** | 重构同振幅 ⇒ S 唯一，`c = 0` |
| G11 五字段唯一性 | `no_uniform_fixed_point_unique_five` | **A（否定）** | 左投影模型每点不动，唯一性不成立 |

### §11.6 仍未解决（不降格为「待形式化」）

| 项 | 档位 | 说明 |
|---|---|---|
| V1 A5 测度刚性 | **C（只能作诠释假设）** | 需要路径积分/测度论层；v23 只有 `actionPhase` 与 `amplitude`，没有可赋测度的因果集范畴，无法表述「同构因果集上测度相同」。任何当前形式化都只是把结论重述为假设。 |
| V1 A2 RG 流 | **C（只能作诠释假设）** | v23 无尺度参数与重整化算子；`SequenceStructure` 的层级不是 RG 半群。只能保留为跨框架诠释。 |
| V1 A1 全息涌现 | **C（只能作诠释假设）** | operad 的「边界决定体」在 v23 中没有对应的代数结构；`AxiomA.input=[]` 使边界信息为空，不能承载全息原理。 |
| operad 因果性与 v23 闭包的真正接口 | **未解决** | 需要先在 v23 内定义可组合的「过程范畴」；当前 `compose` 是单层二元运算，不能表达 operad 的多输入复合。 |

### §11.7 构建验收

- 单模块：`lake build CSQIT_V1Bridge.LayerWitness` 成功（265s）。
- 全量：`lake build` 成功，**2342 jobs**（单进程、无并发构建命令）。
- 依赖注记：最初用 `amplitude n = exp(i(n+1))` 需要 `Real.irrational_pi`，
  会引入 `Analysis.Real.Pi.Irrational` 的测度/积分依赖树（缺 223 个模块）；
  改为相位角 `π√2` 后只需 `√2` 无理（`NumberTheory.Real.Irrational`），
  依赖缺口降到 3 个模块，构建可复现且更轻。
- 新增模块含 8 条 theorem、2 个 def、2 个 instance，零 `sorry`、零 `axiom`；
  `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动
  （仅 `lakefile.lean` 加一行 root）。

## §12 第十三轮：结构硬边界与因果集（2026-11-07）

承接 §11（停在 G11：五字段下不动点唯一性不成立）。本轮从该现场继续，
新增三个独立模块，全部只 import 既有定义，零新增 axiom、零 sorry，
不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件：

- `CSQIT_V1Bridge/StructuralLimits.lean`（G12、G14、G15）；
- `CSQIT_V1Bridge/CausalSetWitness.lean`（G16）；
- `CSQIT_V1Bridge/NonTotalModel.lean`（G17）。

### §12.1 G12：保振幅自映射必为恒等（A 档，否定）

`AmplitudePreserving φ := ∀ α, amplitude (φ α) = amplitude α`。
由 `AxiomC.amplitude_injective` 立即得到
`amplitude_preserving_apply_eq_self`：`φ α = α`；进而
`amplitude_preserving_eq_id`：`φ = id`。

更强形式 `amplitude_scale_action_trivial`：任意参数族
`ρ : S → C → C`，只要每个 `ρ s` 保振幅，则 `ρ s = id` 对所有 s 成立。
这里**不要求** `S` 是幺半群、`ρ` 是作用，故对通常的 RG 流定义自动成立。
`amplitude_symmetry_subsingleton` 进一步说明振幅层的对称群是平凡的。

**判定**：定理本身 **A**。它排除的是「把 RG 固定点实现为保振幅的规则
自映射」这一最小翻译：该翻译下不存在非平凡固定点流。
V1 A2 的完整语义（存在尺度参数、粗粒化算子、耦合跑动）在 v23 中仍无
承载对象，**仍为 C**。不得把「G12 已证」写成「RG 流已证否」。

### §12.2 G14：任意因果层的定向性（A 档，结构）

`compose_comm_of_axiomC` 把 `TwoAspectNoFinite` 的条件定理实例化为
**无条件**结论：任何 `AxiomC` 模型都满足
`compose α β = compose β α`。由此在任意
`V1CausalAmplitudeLayer` 中：

| 命题 | 定理 | 内容 |
|---|---|---|
| 复合是双方上界 | `layer_common_upper_bound` | `α ≺ α∘β` 且 `β ≺ α∘β` |
| 向上定向 | `layer_upward_directed` | 任意两元素有共同上界 |
| 无幂等元 | `layer_compose_self_ne` | `α∘α ≠ α` |
| 无极大元 | `layer_no_maximal` | 每个事件都有后继 |
| 每步双前驱 | `layer_step_two_predecessors` | 同一后果有两个不同直接前驱（当 `α ≠ β`） |

**判定**：定理 **A**。结构含义：该因果层**不带方向信息**。
`compose` 交换使「α 先于 β」与「β 先于 α」不可区分；V1 若把 operad
复合的**有序输入**当作非交换方向，则该要求与 v23 的 AxiomC **冲突（D）**；
若把方向当作额外标注，则 v23 无对应结构（**C**）。两种读法都不允许
把「方向」写成从 compose 导出。这也从结构上再次确认 G1 的否定结论。

### §12.3 G15：边界通道退化（A 档，接口否定）

`boundary_input_constant`（CompilerAxiom）与 `causal_boundary_constant`
（AxiomA）都给出：任意两条规则的 `input` 相同（均为 `[]`）。
因此：

- `boundary_input_not_injective`：非平凡规则集上 `input` 不是单射；
- `boundary_determined_constant`：任何 `h = g ∘ input` 都是常值；
- `boundary_determined_not_injective` / `causal_boundary_determined_not_injective`：
  任何只经 `input` 通道的「边界 → 体」映射不可单射。

**判定**：三条定理 **A**。V1 A1 若限定在 v23 的唯一「边界」通道
（`input`）上，则「边界决定体」在该通道上**已证退化**；
但 A1 的整体语义（C*-代数等距同构、全息映射）在 v23 中仍无承载对象，
**整体仍为 C**。区分：接口否定是 A，原主张是 C。

### §12.4 G16：见证模型的因果集公理（A 档，存在性）

在 G8 的见证模型（`C = ℕ`，`compose a b = a+b+1`，
`amplitude n = exp(i(n+1)·π√2)`）上定义可达序
`witnessReach a b := ∃ γ, b = a+γ+1 ∧ b ≠ a`（即 `b = compose a γ` 且不相等）。

| 命题 | 定理 | 内容 |
|---|---|---|
| 刻画 | `witnessReach_iff_lt` | `witnessReach a b ↔ a < b` |
| 无环 | `witnessReach_irrefl` | — |
| 传递 | `witnessReach_trans` | — |
| 局部有限 | `witnessReach_interval_finite` | 每区间含于 `Icc a b`，故有限 |
| 因果集 | `witness_is_locallyFiniteCausalSet` | 打包为 `LocallyFiniteCausalSet ℕ witnessReach` |
| 全序 | `witnessReach_total` | `a ≠ b ⇒ a ≺ b ∨ b ≺ a` |
| 相容 | `witnessReach_compatible` | `a ≺ compose a b` |
| 无极大元 | `witnessReach_no_maximal` | — |

**判定**：全部 **A**。这把 V1/V7 D2.2、T2.1 的「局部有限严格偏序」
片段落到一个具体、非有限、振幅非平凡的合法 v23 模型上。
注意：只证明**该模型**是因果集，不是「所有模型都是因果集」。

### §12.5 G17：非全序模型——线性时间不被强制（A 档，否定）

构造 `PairRule = (ℕ×ℕ) \ {(0,0)}`，`pairCompose u v = u + v`（分量加法），
`pairAmplitude u = exp(i·2π·(√2 u₁ + √3 u₂))`。

- `pairAxiomA` / `pairAxiomC`：满足 v23 两条公设；振幅单射归约为
  `sqrt_two_three_linear_independent`（`√2·A + √3·B = m` 只有零解），
  其证明用 `√2`、`√3`、`√6` 无理（`not_isSquare_three` / `not_isSquare_six`）。
- `pairReach_iff`：可达序恰为分量偏序「逐分量 ≤ 且不相等」。
- `pairReach_irrefl` / `pairReach_trans` / `pairReach_compat` /
  `pair_no_right_id`：严格偏序、相容、无右作用元。
- `pairLayer`：以可达序为因果序的显式因果-振幅层。
- `pairReach_not_total`，`exists_nontotal_causal_layer`：取 `(1,0)` 与 `(0,1)`，
  二者不可比，故该层**非全序**。

**判定**：全部 **A**。结论：在 v23 中「因果序是否为链」是**模型相关**的，
不能由 `compose` + `amplitude_injective` 强制。G16 给链，G17 给非链，
两者都是合法模型。因此 V1 若需要线性全局时间，必须把它作为额外结构
（层级/时间参数）加入；这属于 **B（需新增定义后可条件化）**，
不是「待形式化」，也不是从现有公设可导出。

### §12.6 四档汇总（本轮）

| 目标 | 定理 | 档位 | 结论 |
|---|---|---|---|
| G12 保振幅 ⇒ 恒等 | `amplitude_preserving_eq_id` / `amplitude_scale_action_trivial` | **A（否定）** | 振幅层上无非平凡 RG 固定点流 |
| G14 compose 交换 | `compose_comm_of_axiomC` | **A** | AxiomC 模型的组合无条件交换 |
| G14 层定向 | `layer_common_upper_bound` / `layer_upward_directed` | **A** | 层序向上定向、每步双前驱 |
| G14 层无极大元 | `layer_compose_self_ne` / `layer_no_maximal` | **A** | 时间无终点 |
| G15 边界退化 | `boundary_input_not_injective` / `boundary_determined_not_injective` | **A（接口否定）** | 只经 input 的全息映射必常值 |
| G16 因果集 | `witness_is_locallyFiniteCausalSet` | **A（存在性）** | 见证模型满足局部有限严格偏序公理 |
| G16 链 | `witnessReach_total` | **A** | 见证模型给线性时间 |
| G17 非全序 | `pairReach_not_total` / `exists_nontotal_causal_layer` | **A（否定）** | v23 不强制线性全局时间 |

### §12.7 对 V1 两个问题的直接答复

1. **因果偏序能否在不新增公设下从现有结构导出？**
   不能。G1 已给出否定；本轮补上两条更强的结构理由：
   （a）AxiomC 使 `compose` 交换（G14），方向信息不可由复合导出；
   （b）层序虽是严格偏序且向上定向（G14），但其「是否为链」依赖模型
   （G16 链、G17 非链）。要得到 V1 所需的**有向线性**因果序，必须新增
   方向/时间结构，属 B；若坚持方向来自非交换 operad 复合，则与 AxiomC
   冲突，属 D。
2. **V1 的因果性与振幅层能否作为独立结构层架在 v23 之上？**
   能，但带条件：当且仅当模型无右作用元（G6），且载体无限（G7）；
   G8 给出非空洞见证。振幅层无需外加，`AxiomC.amplitude` 唯一决定 S
   （G4/G10）；因果层以可达序为典范最小序（G9）。**层的存在性是 A**；
   **层的线性形态不是 A**（G16/G17），必须作为额外假设。

### §12.8 仍未解决（本轮不降格）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| V1 A5 测度刚性 | **C** | 无变化。仍缺路径积分/测度论层，无法表述「同构因果集上测度相同」。 |
| V1 A2 RG 流 | **C** | 部分收口：振幅层上的非平凡实现已被 G12 否定（A）；完整尺度/粗粒化语义仍 C。 |
| V1 A1 全息涌现 | **C** | 部分收口：唯一边界通道 `input` 已证退化（G15，A）；C*-代数语义仍 C。 |
| operad 多输入复合 | **未解决** | `compose` 仍是单层二元运算；G14 进一步说明它交换，不能表达有序多输入。要形式化必须新增 operad 类型，属 B 的前置定义工作。 |

### §12.9 构建验收

- 单模块：`StructuralLimits`、`CausalSetWitness`、`NonTotalModel` 各自构建成功。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2345 jobs**（新增 3 个 root）。
- 零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 内容零改动，
  既有 V1Bridge 文件零改动（仅 `lakefile.lean` 追加 3 行 roots）。

## §14 第十四轮：因果层上的幂结构（2026-11-07）

承接 §12（停在 G17：非全序因果模型）。上一轮已证因果层存在于
「无限 + 无右作用元」模型上（A，G6/G7/G8），但 G14 只给出
「层中每个元素有后继」（存在量词），没有具体迭代方式。
本轮往下挖事件结构，新增独立模块
`CSQIT_V1Bridge/PowerStructure.lean`。

### §14.1 G18a：无右作用元 ⇒ 幂两两不同（A 档，核心引理）

定义幂序列 `power compose α n = α, α∘α, α∘α∘α, ...`（显式 compose 参数，
避免 typeclass instance 隐式解析失败）。先证幂加法公式（只用 compose assoc，
不需要交换）：`power compose α n ∘ power compose α m = power compose α (n+m+1)`。

反证：若 n < m 且 power α n = power α m，令 d = m - n ≥ 1，
则 power α m = power α n ∘ power α (d-1)（由加法公式），
直接违反无右作用元条件 `h_no_id`。对称情形 m < n 同理。

**判定**：只用 compose assoc + h_no_id，不需要 compose 交换，**A 档**。

### §14.2 G18b：可达序下幂严格递增（A 档）

取 γ = α，直接满足可达序 `α ≺ α∘α` 的见证条件；
严格不等由 G18a（n ≠ n+1）给出。
把「存在后继」升级为「可计算无穷链」。**A 档**。

### §14.3 G18c：amplitude 幂性质（A 档）

三条子引理：
1. `amplitude (power α n) = (amplitude α)^(n+1)`（只用 comp_rule）
2. `amplitude α ≠ 1`（只用 h_no_id α α + amplitude_injective）
3. amplitude 幂两两不同（直接用 amplitude_injective + G18a）

第三条**独立于 amplitude α ≠ 1 的显式假设**——只要 amplitude 单射、
compose assoc、无右作用元，amplitude 幂就两两不同。**A 档**。

### §14.4 G19：amplitude 不能是有限阶单位根（A 档，G18c 直接推论）

若 amplitude α 有有限阶 d（(amplitude α)^d = 1），则
amplitude (power α d) = (amplitude α)^(d+1) = amplitude α = amplitude (power α 0)，
与 amplitude_powers_ne（d ≠ 0 ⇒ amplitude (power α d) ≠ amplitude (power α 0)）
矛盾。

**判定**：amplitude 值域在因果层模型上不能是离散有限集合。**A 档**。
这条比 G18c 弱，但表述更贴近 V1 A5（测度刚性）的最小翻译。

### §14.5 四档汇总（本轮）

| 目标 | 定理 | 档位 | 结论 |
|---|---|---|---|
| G18a 幂两两不同 | `no_right_id_implies_powers_ne` | **A** | compose assoc + h_no_id ⇒ 所有幂两两不同 |
| G18b 可达序递增 | `power_reachable_succ` | **A** | 幂构成严格递增可达链 |
| G18c amplitude 幂 | `amplitude_pow_eq_pow_amplitude` | **A** | amplitude (power α n) = z^(n+1) |
| G18c amplitude≠1 | `amplitude_ne_one_of_no_self_idem` | **A** | z ≠ 1（比 G14 更底） |
| G18c 振幅幂不同 | `amplitude_powers_ne` | **A** | amplitude 幂两两不同（直接用单射） |
| G19 无有限阶 | `amplitude_not_finite_order` | **A** | amplitude 值域不能是有限循环群 |

### §14.6 对 V1 两个问题的补充答复

1. **因果层里事件结构有多丰富？**
   至少**必含无穷递增幂链**（α, α∘α, α∘α∘α, ...），
   每步都是可计算的迭代，且每个幂的振幅也两两不同。
   这把 G14 的「无极大元」从定性升级为定量。

2. **amplitude 值域的代数约束？**
   不能是有限循环群（G19），且 amplitude α ≠ 1（G18c）。
   这是 V1 A5（测度刚性）能在 v23 内表达的**最小代数约束**——
   至少振幅层不能是平凡的有限群。完整测度论语义仍 C。

### §14.7 仍未解决（本轮不降格）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| V1 A5 测度刚性 | **C** | 部分收口：amplitude 无有限阶（G19，A）；完整测度论层仍 C。 |
| V1 A2 RG 流 | **C** | 无变化。 |
| V1 A1 全息涌现 | **C** | 无变化。 |
| operad 多输入复合 | **未解决** | 无变化。 |

### §14.8 构建验收

- 单模块：`lake build CSQIT_V1Bridge.PowerStructure` 成功（265s）。
- 全量：`LAKE_JOBS=1 lake build` 成功，**2347 jobs**（+2，含 G19 增量）。
- 零新增 axiom、零 sorry；只新增 `PowerStructure.lean` 并
  `lakefile.lean` 追加 1 行 root；`CSQIT_W1` / `CSQIT_Enhanced` 内容零改动。

### §14.9 Commit 日志

- `178fd7b feat(v1bridge): add G18 power structure on causal layers`
- `f2f9654 feat(v1bridge): add G19 amplitude not finite-order (PowerStructure)`

## §15 第十五轮：作用量的规范自由度与有序 operad 的不可嵌入（2026-11-07）

承接 §14（停在 G19：amplitude 不能是有限阶单位根）。§14 留下的问题是：
G19 只给出「振幅值域不能有限」，但 V1 A5（测度刚性）若要成立，
至少需要「作用量 S 由因果/组合结构决定」。本轮把这一最小代数翻译
正面检验，并给出否定。新增独立模块：

- `CSQIT_V1Bridge/GaugeAndEndo.lean`（G20–G21）
- `CSQIT_V1Bridge/OperadImpossibility.lean`（G22–G23）

零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge
文件零改动（`lakefile.lean` 仅追加 2 个 root）。

### §15.1 G20：同一 compose 上的两个 AxiomC（A 档，否定）

先证一条一般引理：对任意无理 `s`，`n ↦ exp(i·(n+1)·π·s)` 是单射
（`circleAmplitude_injective_of_irrational`）。这把 `LayerWitness` 里
只对 `s = √2` 成立的证明一般化。

继而取 `s = 2√2`，得到第二个 `AxiomC` 结构 `altAxiomC`，与
`witnessAxiomC` **共用同一个 `AxiomA`（`compose a b = a+b+1`）**，
但振幅不同。关键链条：

1. `altAmplitude 0 = witnessAmplitude 0 * witnessAmplitude 0`
   （`altAmplitude_zero_eq_sq`，相位角翻倍）；
2. 由 `witnessAmplitude 0 ≠ 0` 且 `≠ 1`，得
   `altAmplitude 0 ≠ witnessAmplitude 0`（`altAmplitude_zero_ne_witness`）；
3. 振幅差异经 `actionPhase_reconstructs_amplitude` 提升为作用量差异
   （`actionPhase_ne_of_amplitude_ne`）；
4. 因此存在同一 `compose`、不同 `actionPhase` 的两个 `AxiomC`
   （`actionPhase_not_determined_by_compose`）。

**判定**：A 档（否定式）。结论：**S 不是 compose / 因果结构的函数**；
V1 A5 的「S 由同构类决定」不能在 v23 的唯一可用通道上作为定理成立。

**边界**：这**不**否定 G10。G10 说的是「给定 amplitude，S 唯一且 c = 0」；
G20 说的是「amplitude 本身不被 compose 决定」。二者合起来是完整图景：
唯一性只相对于一个已选定的振幅（一个规范切片）。A5 的完整测度论语义
仍是 **C**，不能写成「A5 已证否」。

### §15.2 G21：见证模型的自同态分类（A 档）

对 `(ℕ, a+b+1)` 的任意自同态 φ（`φ(a+b+1) = φ(a)+φ(b)+1`），
证明 `φ(n) = φ(0) + n·(φ(0)+1)`（`witnessEndo_classification`）。
由此：

| 命题 | 定理 | 档位 |
|---|---|---|
| 自同态完全分类 | `witnessEndo_classification` | **A** |
| 保振幅 ⇔ φ(0)=0 ⇔ φ=id | `witnessEndo_amplitude_iff` | **A** |
| `n↦2n+1` 严格递增、单射 | `doubleEndo_strictMono` / `doubleEndo_injective` | **A** |
| `n↦2n+1` 不满射（0 不在像中） | `doubleEndo_not_surjective` | **A（否定）** |
| `n↦2n+1` 不保振幅 | `doubleEndo_not_amplitude_preserving` | **A（否定）** |
| 非平凡自同态存在但必改振幅 | `witnessEndo_nontrivial_exists` | **A** |

结构含义：若把「RG 粗粒化」翻译为 compose-自同态，则 v23 允许
非平凡、保序、单射、不满射的流（`n ↦ 2n+1`），但它必然改变振幅；
再结合 G12（任意保振幅自映射必为恒等），得到「保 S 的非平凡流不存在」。
这仍不是「A2 已证否」：V1 A2 的完整尺度/粗粒化语义保持 **C**。

### §15.3 G22：有序二叉树的结合塌缩（A 档，否定）

V1 A1 的 operad 不只有二元复合，还有**有序多输入**与括号树。本轮
定义有序二叉树 `OrderedTree` 与按左右顺序的装配 `treeEval`，证明：

- `treeEval_eq_power_leafCount`：只要 `compose` 结合，任意树的值
  只依赖叶子数 `leafCount`，**与树形无关**；
- `treeEval_not_injective`：取同叶子数的两棵不同树，值相同；
- `no_faithful_ordered_embedding`：不存在满足
  `F (node l r) = compose (F l) (F r)` 的**单射** `F`；
- `no_faithful_ordered_embedding_axiomA`：直接实例化 `AxiomA.compose_assoc`。

**判定**：A 档（否定）。这比 G14 更硬：G14 只说明二元复合交换；
G22 说明**即使放弃交换律，结合律本身**已足以消灭括号结构。
因此 A1 的有序 operad 不能经 `compose` 忠实表示——这是接口否定（A），
A1 的 C*-代数/全息语义整体仍 **C**。

### §15.4 G23：自生成满射的一般 Cantor 否定（A 档，否定）

证明：任意**非平凡**类型 α 上不存在满射 `Φ : α → (α → α)`
（`no_surjective_self_pi`，对角化）。这把 G3 的 `Bool` 有限反例
推广到所有非平凡载体，关闭 22 号 §5.3 登记为「未机检」的无限情形。

**边界**：该定理针对 A2 的**一元翻译**（`End(O)` 读作 `O → O` 全体）。
V1 A2 的原生 operad 语义（`Φ : O → End(O)` 满于 operad 自同态）
仍为 **C**；不能把本条写成「A2 已证否」。`Unit` 是唯一例外
（函数空间单点），故 `Nontrivial` 不可去。

### §15.5 四档汇总（本轮）

| 目标 | 定理 | 档位 | 结论 |
|---|---|---|---|
| G20 相位族单射一般化 | `circleAmplitude_injective_of_irrational` | **A** | 任意无理 s 给出单射振幅族 |
| G20 备选 AxiomC | `altAxiomC` | **A（存在性）** | 与见证模型同一 compose、不同振幅 |
| G20 振幅差异 | `altAmplitude_zero_ne_witness` | **A（否定）** | 备选振幅 ≠ 见证振幅 |
| G20 作用量差异 | `actionPhase_not_determined_by_compose` | **A（否定）** | S 不由 compose/因果结构决定 |
| G21 自同态分类 | `witnessEndo_classification` | **A** | φ(n)=φ(0)+n(φ(0)+1) |
| G21 保振幅判据 | `witnessEndo_amplitude_iff` | **A** | 保振幅 ⇔ φ=id |
| G21 非平凡流实例 | `witnessEndo_nontrivial_exists` | **A（否定）** | 保序非满射流存在但必改 S |
| G22 树值只依赖叶子数 | `treeEval_eq_power_leafCount` | **A** | 结合律消灭括号信息 |
| G22 不存在忠实装配 | `no_faithful_ordered_embedding_axiomA` | **A（否定）** | 有序 operad 不能嵌入 v23 |
| G23 无自生成满射 | `no_surjective_self_pi` | **A（否定）** | 任意非平凡 α 上不可能 |

### §15.6 仍未解决（本轮不降格）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| V1 A5 测度刚性 | **C** | 其**最小代数翻译被 G20 否定（A）**：S 不被 compose 决定。完整路径积分/测度论语义仍 C。 |
| V1 A2 RG 流 | **C** | G21 把「保 S 的流」封死（A）；完整尺度语义仍 C。 |
| V1 A1 全息涌现 | **C** | G22 否定其有序 operad 的 compose 通道（A）；C*-代数语义仍 C。 |
| operad 多输入复合 | **部分收口** | 有序二叉树通道已证不可能（G22，A）；带颜色/多类型的完整 operad 仍为 B（需新增 operad 类型定义后才可陈述）。 |

### §15.7 构建验收

- 单模块：`lake build CSQIT_V1Bridge.GaugeAndEndo` 成功（274s）；
  `lake build CSQIT_V1Bridge.OperadImpossibility` 成功（251s）。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2348 jobs**。
- 零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 内容零改动；
  既有 V1Bridge 文件零改动（`lakefile.lean` 追加 2 行 roots）。

### §15.8 Commit 日志

- `5f61f8a feat(V1Bridge): G20-G21 作用量规范自由度与见证模型自同态分类`
- `e9c938a feat(V1Bridge): G22-G23 有序 operad 不可嵌入与自生成满射的 Cantor 否定`

---

## §16 第十六轮（2026-11-07）：G24 振幅层完全分类 + G25 颜色 operad 通道否定

本轮从 §15.6 的两个未封口项出发：G20 只证明了「存在两个 AxiomC」，
本升级为**全部枚举**；§15.6 登记的「带颜色 operad 仍为 B」补上定义并
给出否定定理。模块：`CSQIT_V1Bridge.AxiomCClassification`、
`CSQIT_V1Bridge.ColoredOperadNoGo`。

### §16.1 G24：见证 compose 上 AxiomC 的完全分类（A 档）

在 `compose a b = a+b+1` 的模型上（见证模型，v23 唯一非空通道）：

- `amplitude_eq_pow_of_witness_compose`（G24a）：任何 AxiomC 必有
  `amplitude n = amplitude 0 ^ (n+1)`。**一个点决定整个振幅层**。
- `injective_pow_iff_not_root`（G24b）：`|c| = 1` 时 `n ↦ c^(n+1)` 单射
  ⟺ `c` 非单位根。
- `powAxiomC`（G24c，构造方向）：任何非单位根圆点 `c` 反向给出合法
  AxiomC（声明为 `@[implicit_reducible]` def，不注册 instance）。
- `axiomC_eq_iff_zero_eq`（G24d）：两个 AxiomC 相等 ⟺ 0 处振幅相等。
  **振幅层数据无冗余：恰为一个圆上非单位根参数。**
- `actionPhase_powAxiomC_smul`（G24e）：`S(n) = (n+1) • S(0)`——
  作用量是生成元相位的整数倍，作用量层无独立自由度。
- `witness_not_root`（G24f）：见证参数 `exp(iπ√2)` 非单位根，
  witnessAxiomC 是分类空间的非退化成员。

**判定**：全部 **A 档**（既有 AxiomA/AxiomC 定义上直接陈述并机检）。

**信息增益**：
1. G20 从「存在两个」升级为「全部枚举」：见证 compose 上的振幅层 =
   `{c^(n+1) : c ∈ 圆, c 非单位根}`，与 `{c}` 一一对应；`altAxiomC`
   （`c' = exp(2iπ√2) = c²`）只是其中一个成员。
2. 回答用户重点问题 #2 的振幅层部分：**振幅层没有更多可挖的东西**——
   它是单参数层，全部内容 = 单点相位的整数倍扫描。
3. 结合 G21（自同态分类）与 G24：同一 compose 上「因果-振幅」组合的
   全部自由度 = `(φ(0), c)` 两点数据，且两者独立（G20/G21）。

**边界（不夸大）**：分类只在 `compose = a+b+1` 的模型上成立。
一般模型（左投影、加法、非见证的 AxiomA）上 AxiomC 空间的分类
**未做**，不声称。登记为未解决。

### §16.2 G25：有色 operad 保单位表示不可嵌入（B 档：新增定义后可证）

§15.6 登记「带颜色 operad 需新增 operad 类型定义后才可陈述」。本轮
新增最小定义并给出否定：

- `ColoredUnits`：有色 operad 的最小承重切片（颜色类型 + 每颜色操作
  集合 + 每颜色单位操作）。否定只用到这三条字段，故对**完整**有色
  operad（多输入、结合性、equivariance 全加上）自动成立——
  条件越弱，否定越强。
- `ColoredRepresentation` / `UnitalColoredRepresentation`：单载体表示
  及其保单位条件（单位操作映为恒等函数，任何 operad 表示的必要条件）。
- `colored_representation_not_injective`（G25a）：颜色 ≥ 2 时任何保单位
  表示必不单射——不同颜色的单位操作被迫碰撞（恒等函数只有一个，
  而单位操作随颜色而多）。
- `trivialRep_not_injective`（G25b）：双颜色见证实例。
- `colored_faithful_iff_subsingleton_color`（G25c）：接口陈述——
  compose 通道至多承载单色 operad。

**判定**：**B 档**（新增 `ColoredUnits` 定义后才可陈述；陈述后为 W1
机检证明，零新增 axiom、零 sorry）。不是 C 档——它已是定理；不是
A 档——定义是本轮新增。

### §16.3 A1 operad 通道的三重封死（结构性总结）

| operad 自由度 | 否定 | 机制 |
|---|---|---|
| 有序性（括号） | G22（A） | 结合律单独足以消灭树形信息 |
| 颜色性（多类型） | G25（B） | 单载体上单位操作随颜色碰撞 |
| 多输入复合 | G22（A） | 多输入经二元折叠退化为幂 |

结论：V1 A1 的 operad 语义在 v23 的单 compose 通道上**没有忠实表示的
可能空间**。这仍是接口否定，不是 A1 证否：A1 的 C*-代数/全息语义
不受影响，仍为 **C**。

**边界**：G25 不排除「每颜色一个独立载体」的多载体表示——那需要
引入载体族类型层，超出 v23 的单 compose 通道，如实登记为未做（C 方向）。

### §16.4 仍未解决（滚动更新）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| V1 A5 测度刚性 | **C** | 无变化（G20 的否定已收口其最小翻译；完整语义缺路径积分/测度论层） |
| V1 A2 RG 流 | **C** | 无变化 |
| V1 A1 全息涌现 | **C** | operad 通道三重封死（G22+G25）；C*-代数语义仍 C |
| 一般模型上 AxiomC 分类 | **未做（新登记）** | G24 只覆盖 witness compose；其他 AxiomA 模型的振幅层分类未做 |
| 多载体有色表示 | **未做（新登记）** | 需载体族类型层，超出当前框架 |
| V1 A3（纠缠熵） | **C** | 无变化 |
| V1 观察者层 | **C** | 无变化 |

### §16.5 构建验收

- 单模块：`lake build CSQIT_V1Bridge.AxiomCClassification` 成功（259s）；
  `lake build CSQIT_V1Bridge.ColoredOperadNoGo` 成功（257s）。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2350 jobs**。
- 零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 内容零改动；
  既有 V1Bridge 文件零改动（`lakefile.lean` 追加 2 行 roots）。

### §16.6 Commit 日志

- `963f4d6 G24: witness-compose AxiomC full classification (amplitude n = c^(n+1), injective iff c non-root-of-unity, S(n) = (n+1)•S(0))`
- `34f55ed G25: colored operad unital representation no-go (faithful only if single color; two-color witness) [B-tier, new definition]`

## §17 第十七轮（2026-11-07）：G26–G28 一般模型上的 AxiomC 空间

本轮从 §16.4 新登记的未做项①「一般模型上 AxiomC 分类」出发：G24 只
覆盖 witness compose（`a+b+1`），本模块把分类推进到一般模型层——
给出一般**障碍**判据、第二个规范模型（加法 `a+b`）的**完全分类**、
以及两个非空分类空间的**同构**。模块：
`CSQIT_V1Bridge.GeneralModelClassification`（新增，v0.1.0）。

### §17.1 G26：一般障碍定理（A 档，对任意 AxiomA 模型成立）

无载体限制、无模型类假设（除 Nontrivial）：

- `amplitude_eq_one_of_idempotent`（G26a）：幂等元必映到 1。
  机制：`amp e = amp (e∘e) = amp e²`，非零消去。
- `amplitude_eq_one_of_left_unit`（G26b）：左单位元映到 1。
- `no_axiomC_of_left_absorbing`（G26c，空空间判据 I）：左吸收元存在
  ⟹ AxiomC 空间为空（全部振幅被迫为 1，与单射矛盾）。
- `no_axiomC_of_right_absorbing`（G26d，空空间判据 II）：右吸收元同理。
- `no_axiomC_of_two_idempotents`（G26e，空空间判据 III）：两个不同
  幂等元 ⟹ 空间为空。
- `no_axiomC_leftAbsorbing`（G26f）：具体实例——左吸收模型
  `leftAbsorbingAxiomA`（`compose a b = a`，即五字段 `leftProjection`
  的 AxiomA 版）上 AxiomC 空间为空。

### §17.2 G27：加法模型的完全分类（A 档）

在 `compose a b = a + b` 的模型上（广义签名，不限于 `addModel`）：

- `amplitude_eq_pow_of_add`（G27a，主引理）：任何 AxiomC 必有
  `amplitude n = (amplitude 1)^n`。**与 witness 的结构差别**：加法
  模型含幂等元 0，G26a 迫 `amplitude 0 = 1`，自由参数退到 1 处；
  witness 无幂等元，参数留在 0 处。
- `injective_pow_zero_iff_not_root`（G27b）：`n ↦ c^n` 单射 ⟺ `c`
  非单位根（对照 G24b 的 `c^(n+1)` 版）。
- `addPowAxiomC`（G27c，构造方向）：任何非单位根圆点 `c` 反向给出
  合法 AxiomC（`@[reducible]` def，广义到任意加法型模型）。
- `axiomC_add_eq_iff_one_eq`（G27d）：相等 ⟺ 1 处振幅相等——
  数据无冗余，恰为一个圆上非单位根参数。
- `actionPhase_addPowAxioC_smul`（G27e）：`S(n) = n • S(1)`（对照
  G24e 的 `(n+1) • S(0)`：平移一位，参数点从 0 换到 1）。
- `addAxiomCOfWitness`（G27f，非空性）：见证参数 `exp(iπ√2)` 给出
  具体成员。

### §17.3 G28：分类空间双射（A 档）

witness 空间与 add 空间由「单点平移」互为逆：

- `shiftAxiomC`（G28a）：`(shift χ)(n) = χ(n+1)`，add → witness。
- `unshiftAxiomC`（G28b）：`(unshift ψ)(n) = ψ(0)^n`，witness → add。
- `unshift_shiftAxiomC` / `shift_unshiftAxiomC`（G28c/d）：往返为 id
  （振幅函数层面）。
- `axiomC_shift_bijective`（G28e）：shift 是双射——**两个分类空间
  同构**：同一参数 c 的两种求值（`c^n` 与 `c^(n+1)`），振幅层无
  本质差异。
- `shiftAxiomC_param` / `unshiftAxiomC_param`（G28f）：参数对应——
  两个空间的参数是**同一个** c，双射不改变 U(1) 相位数据。

**判定**：G26/G27/G28 全部 **A 档**（既有 AxiomA/AxiomC/addModel/
witnessAxiomA 定义上直接陈述并机检；`leftAbsorbingAxiomA` 是具体
模型 def，不是公设）。零新增 axiom、零 sorry。

### §17.4 结构性结论：AxiomC 空间的三态分类

| 模型形态 | AxiomC 空间 | 判定 |
|---|---|---|
| 含两个不同幂等元 / 左或右吸收元 | **空** | G26c/d/e（A） |
| witness compose（`a+b+1`，无幂等元） | 单参数 `c^(n+1)`，c ∈ 圆∖单位根，参数在 0 | G24（A） |
| 加法 compose（`a+b`，含幂等元 0） | 单参数 `c^n`，参数在 1 | G27（A） |
| witness 与 add 之间 | **同构**（平移双射，参数不变） | G28（A） |

信息增益：1) G24 的分类从单一模型推广为「一般障碍判据 + 两个规范
非空模型完全分类 + 两空间同构」；2) 幂等元障碍（G26a）结构性地
解释了 witness 与 add 的参数点差异（0 vs 1）；3) 「平移一层」不
改变振幅层的本质内容——U(1) 相位数据在双射下保持。

### §17.5 仍未解决（滚动更新）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| 任意 AxiomA 模型的 AxiomC 空间完整分类 | **未做** | 障碍判据 + 两个规范模型分类 + 同构已闭合主体；非吸收、非加法型模型的分类开放 |
| G28 双射的推广 | **未做** | 只连接 witness 与 add，不推广到任意模型对 |
| 有限载体上 AxiomC（ℤ/n 型） | **未做（登记）** | 有限载体上 AxiomC 可非空（参数必为单位根），与 G7「层要求无限载体」对照；未形式化 |
| 多载体有色表示 | **未做** | 无变化（§16.4 登记，C 方向） |
| V1 A5 测度刚性 / A2 RG 流 / A1 全息涌现 / A3 纠缠熵 / 观察者层 | **C** | 无变化 |

### §17.6 构建验收

- 单模块：`lake build CSQIT_V1Bridge.GeneralModelClassification` 成功（268s）。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2351 jobs**，0 error。
- 零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge
  文件零改动（`lakefile.lean` 追加 1 行 root）。
- 工具层经验（记录）：①`@[implicit_reducible]` 的 def 在 default 透明度
  下不展开（rfl/show 穿不过），需 default 展开（如 `unshiftAxiomC_amplitude`
  的 rfl）的 def 必须用 `@[reducible]`；②`where` 语法糖对 class 结果类型
  触发实例合成——结果类型含非注册实例常量（`addModel`）时合成器错拿
  `witnessAxiomA` 而失败，修法：广义化 `{A : AxiomA ℕ ℕ}`（fvar 成为
  局部实例）或改用显式 `@AxiomC.mk` 构造。

### §17.7 Commit 日志

- `cead8a3 G26-G28: AxiomC space on general models (idempotent/absorbing obstructions, add-model full classification c^n, witness=add shift bijection)`

## §18 第十八轮（2026-11-08）：因果层的唯一性二分与 RG 流刚性

本轮回到用户的两个主问题：
  (i) 因果偏序能否在不新增公设的前提下从现有结构导出；
  (ii) V1 的因果性与振幅层能否作为**独立结构层**架在 v23 之上。

前几轮已给出 (i) 的否定式回答（G1：无统一构造；G6：存在性 ⟺ 无右
作用元）。本轮把问题细化到「唯一性」与「流」两个此前未触碰的维度，
新增模块 `CSQIT_V1Bridge.OrderRigidity`（G29–G32）与
`CSQIT_V1Bridge.FiniteSeparation`（G33）。

### §18.1 G29：全序 ⇒ 相容严格偏序唯一（A 档）

- `eq_reach_of_reach_total`（G29a，一般定理，纯 `AxiomA`，不需
  `AxiomC`）：若可达关系在所有不同点对上至少一个方向成立，则任何
  相容严格偏序 `r`（反自反 + 传递 + `r α (α∘β)`）都满足
  `r x y ↔ ∃ γ, y = x∘γ ∧ y ≠ x`，即 `r` 恰为可达关系。
- `witness_order_unique`（G29b）：见证模型（`compose a b = a+b+1`）上
  相容严格偏序**唯一**，等于 `<`。
- `witness_layer_order_unique` / `witness_two_layers_same_order`
  （G29c/d）：见证模型上任意 V1 因果-振幅层的因果序都等于 `<`；
  两个层可以振幅不同，但**因果序必然相同**。

**读法**：在见证模型上因果层不是独立自由度——`compose` 一旦固定，
因果序被唯一钉死。

### §18.2 G30：非全序 ⇒ 因果序不唯一（A 档）

- `pairAltOrder`：在乘积模型的可达序上只加一条边 `(1,0) ≺ (0,1)`
  并取传递闭包（显式形式为「可达 ∨ `u=(1,0)` 且 `(0,1)` 可达 `v`」）。
- `pairAltOrder_irrefl/_trans/_compat` + `pairAltLayer`：该关系确实是
  合法因果-振幅层。
- `pair_causal_order_not_unique`（G30c）：乘积模型上存在两个因果序
  不同的层。
- `causal_order_uniqueness_dichotomy`（G30d）：见证模型任意两层因果序
  相同；乘积模型存在两层因果序不同。

**读法**：因果层是否为独立结构层，**取决于模型是否分支**。全序时空
上它是冗余结构；非全序（存在不可比较事件）时它是真实选择。

**边界（不写成「待形式化」）**：G30 只证「非全序的上界模型上不唯一」
（构造性见证），没有证明一般性反命题「非全序 ⇒ 必不唯一」。

### §18.3 G31/G32：RG 流 —— 因果序不变、振幅极脆（A 档）

对见证模型的任意自同态 `φ`（满足 `φ(a+b+1) = φ a + φ b + 1`）：

- `witnessEndo_strictMono`（G31a）：`φ` 严格单调。
- `witnessEndo_order_iff`（G31b）：`φ a < φ b ↔ a < b`，即 `φ` 是
  序嵌入。
- `witnessEndo_preserves_causal_order`（G31c）：`φ` 保持典范因果序。
- `witnessEndo_amplitude_preserving_eq_id`（G31d）：保振幅 ⟹ `φ = id`
  （由 G21 的「保振幅 ⟺ φ0 = 0」加分类式得到，比 G12 的表述更强）。
- `witnessEndo_surjective_eq_id`（G31e）：满射 ⟹ `φ = id`，即**不存在
  非平凡的粗粒化流**。
- `rg_flow_structure`（G32）：把上述四条合并为一条结构陈述。

**读法**：因果序对全部 RG 流不变；振幅只对恒等流不变；流不可能满射。
这为 V1 A2（RG 流）在 v23 中给出最锐利的最小翻译。

### §18.4 G33：有限载体上振幅/因果分离（A 档）

- `boolAxiomA`（G33a）：`C = Bool`，`compose = 异或` 满足 `AxiomA`。
- `boolAxiomC`（G33b）：`amplitude(false)=1`、`amplitude(true)=-1`
  单射、单位模、乘法性 ⟹ `AxiomC` 在**有限载体**上非空。
- `bool_amplitude_pow_two`（G33c）：振幅是二次单位根——与 G19
  「无限无右作用元模型上振幅不可为有限阶根」形成正面对照。
- `bool_no_causal_layer`（G33d）：同一载体上层不存在（G7）。
- `amplitude_without_causality`（G33e）：两层**逻辑独立**，G7 的限制
  不是空真。

**判定**：G29–G33 全部 **A 档**（机检，无新增公设）。

### §18.5 工具层记录（本轮唯一阻塞）

原计划用 `C : ZMod n` + `ZMod.stdAddChar`（Mathlib
`Analysis/SpecialFunctions/Complex/CircleAddChar`）给出一般 `n` 版本。
在 WSL `Ubuntu_24.04.1_LTS` + `/mnt/d` 上，该导入触发 Mathlib 代数塔
（`RingTheory/Jacobson/Radical`、`Spectrum/Maximal/Defs` 等）大规模
重编译；单模块构建运行超过 30 分钟仍未结束（原始现象：`lake build
CSQIT_V1Bridge.FiniteSeparation` 持续编译 Mathlib 模块，未进入本项目
文件；已用 `pkill` 终止，未产出任何伪造结果）。

处置：改为 `C = Bool` 的最小有限模型，只依赖既有已编译的 `Complex`，
全部证明由 `cases` + `norm_num` 完成；分离结论不受影响（只需一个
有限非空例子即可否定「振幅层要求无限载体」的空真性）。一般 `n`
版本登记为未做。

### §18.6 仍未解决（滚动更新）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| 任意 AxiomA 模型的 AxiomC 空间完整分类 | **未做** | 无变化 |
| G28 双射的推广 | **未做** | 无变化 |
| G30 二分的一般反命题（非全序 ⇒ 必不唯一） | **未做** | 新增登记；本轮只给出构造性反例 |
| 有限载体 AxiomC 的一般 `n`（`ZMod n`）版本 | **未做（登记）** | 由 §18.5 工具层阻塞；`Bool`（n=2）已闭合分离结论 |
| 多载体有色表示 | **未做** | 无变化（C 方向） |
| V1 A5 测度刚性 / A1 全息涌现 / A3 纠缠熵 / 观察者层 | **C** | 无变化 |

### §18.7 构建验收

- 单模块：`OrderRigidity` 284s；`FiniteSeparation` 238s；均 0 error。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2353 jobs**，0 error。
- 零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 内容零改动；
  既有 V1Bridge 文件零改动（`lakefile.lean` 追加 2 行 roots）。

### §18.8 Commit 日志

- `5740a45 G29-G32: causal-order uniqueness dichotomy and RG-flow rigidity`
- `983e608 G33: finite carrier with injective unit-root amplitude but no causal layer`

## §19 第十九轮（2026-11-08）：唯一性二分的一般化——G34

闭合 §18.6 登记的缺口「G30 二分的一般反命题（非全序 ⇒ 必不唯一）
未证」。新增模块 `CSQIT_V1Bridge.OrderUniqueness`（G34），把唯一性
二分从两个典范模型推广到**任意** `AxiomA` 模型。零新增 axiom、零
sorry，不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件。

### §19.1 核心观察：单步可达序 ρ 本身就是相容严格偏序

在无右作用元模型上定义 `oneStepReach A x y := ∃ γ, y = x∘γ ∧ y ≠ x`
（G9/G29 可达序的一般化）。其传递性有一条纯结构的机制：

  `y = x∘γ`、`z = y∘δ` ⟹ `z = (x∘γ)∘δ = x∘(γ∘δ)`（结合律），
  而 `z ≠ x` 恰由无右作用元排除。

结合律把回头路压成单步，无右作用元再把单步回头路排除——两条
既有公理合起来消灭一切环。因此不需要 Mathlib 的传递闭包，ρ 自身
即是最小相容序。由此：

- `oneStepReach_irrefl/_trans/_compat`（G34a）：ρ 反自反、传递、相容。
- `exists_compatible_order_iff_no_right_id`（G34-pre）：**关系级**
  「相容序存在 ⟺ 无右作用元」——纯 `AxiomA`，强于 G6 的层级版本
  （后者需要 `AxiomC`）。G34d/G34-pre 两条经 `#print axioms` 核验
  **不依赖任何公理**。
- `oneStepReach_subset_of_compatible`（G34b）：ρ ⊆ 任何相容序
  （G9 的一般化重述）。

### §19.2 一般反命题的构造（G34d）

给定一对 ρ-互不可达的不同点 x₀, y₀，在 ρ 上「只加一条边
`x₀ ≺ y₀`」并按传递性闭包：

  `extReach u v := ρ u v ∨ ((ρ u x₀ ∨ u = x₀) ∧ (v = y₀ ∨ ρ y₀ v))`

合法性（`extReach_irrefl/_trans/_compat`，全部 A 档）：双新边象限
被 `¬ρ y₀ x₀` 与 `x₀ ≠ y₀` 逐一排除（穿过新边绕回 y₀ ⟺ ρ y₀ x₀）；
且 `extReach x₀ y₀` 成立而 `¬ρ x₀ y₀`，故 extReach ≠ ρ。
`compatible_order_not_unique_of_reach_not_total`：任意无右作用元
模型上，ρ 非全序 ⟹ 存在两个不同的相容严格偏序。

### §19.3 二分主定理（G34e/G34f）

- `causal_order_unique_iff_reach_total`（G34e，关系级，纯 `AxiomA`）：
  无右作用元模型上，**相容严格偏序唯一 ⟺ ρ 全序**。
  (→) 逆否经 G34d；(←) 经 G34c（G29a 的封装）。
- `layer_order_unique_iff_reach_total`（G34f，层级）：同样的二分对
  V1 因果-振幅层的因果序成立。配套新增 `compatibleOrderLayer`：
  G6(d) 反方向的非封装形式，`causalOrder` 字段定义地等于输入序
  （绕开 Nonempty 包装导致投影无法还原定义的陷阱）。
- 实例化（G34g）：`witness_order_unique_general`（见证模型落在
  「唯一」侧，只引用 `witnessReach_total`）、
  `pair_relation_order_not_unique`（乘积模型落在「不唯一」侧，
  只引用 `pairReach_not_total` + 一般构造）。

**结构性结论**：因果层的自由度**恰且仅**由「时空中存在 ρ-不可比
事件」产生——这在所有无右作用元模型上成立，不再限于两个典范模型。
G29b/G29c/G29d/G30c 都成为 G34e/G34f 的实例。用户问题 (i) 的答案
最终形态：因果序不是被「导出」为唯一对象，而是被**二分**——其
唯一性等价于一条可判定的模型性质（ρ 全序）。

### §19.4 仍未解决（滚动更新）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| 任意 AxiomA 模型的 AxiomC 空间完整分类 | **未做** | 无变化 |
| G28 双射的推广 | **未做** | 无变化 |
| G30 二分的一般反命题（非全序 ⇒ 必不唯一） | **已闭合（A）** | G34d + G34e，对任意模型双向成立 |
| 有限载体 AxiomC 的一般 `n`（`ZMod n`）版本 | **未做（登记）** | §18.5 工具层阻塞未变 |
| 多载体有色表示 | **未做** | 无变化（C 方向） |
| V1 A5 测度刚性 / A1 全息涌现 / A3 纠缠熵 / 观察者层 | **C** | 无变化 |

### §19.5 构建验收

- 单模块：`lake build CSQIT_V1Bridge.OrderUniqueness` 成功，0 error，
  计时重建 **180s**（经历 4 轮修复迭代：trans 引理隐式参数在合取项
  位置需 eta 展开、`push_neg` 把 ¬∃ 推成 ∀→ 形状、链式等式方向、
  Or 分支次序）。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2354 jobs**，0 error。
- 公理核验（`#print axioms`）：G34d 与 G34-pre **零公理依赖**；
  G34e/G34f/G34g 仅依赖 Lean 标准公理 `[propext, Classical.choice,
  Quot.sound]`（choice 来自 by_contra/push_neg）。零 sorryAx、零新增公理。
- `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动
  （`lakefile.lean` 追加 1 行 root）。

### §19.6 Commit 日志

- （本轮）`G34: general causal-order uniqueness dichotomy (unique iff reach-total, all AxiomA models)`

---

## §20 第二十轮（2026-11-08）：振幅层的代数结构（G35）与粗粒化刚性（G36）

本轮从 §19.4 的两条登记出发：「有限载体 AxiomC 的一般 `n`（`ZMod n`）
版本」与「任意 AxiomA 模型的 AxiomC 空间完整分类」。新增模块
`CSQIT_V1Bridge.AmplitudeStructure`，零新增 axiom、零 sorry，
不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件。

### §20.1 G35：AxiomC 的代数约束（全部 A 档，任意模型）

核心观察：`AxiomC` 把 `compose` 编码为一个到单位圆的**单射幺半同态**
（`amplitude` 本身）。单位圆的可消性因此反向传递回 `C`，得到：

- `compose_right_cancel`（G35a-1）：`α∘β = α∘γ ⟹ β = γ`。
- `compose_left_cancel`（G35a-2）：`α∘β = γ∘β ⟹ α = γ`。
  两条都**不需要交换性、不需要载体假设**；机制是 `comp_rule` +
  `amplitude_ne_zero` + 复数的左/右消去，最后经 `amplitude_injective`。
- `amplitude_eq_one_of_idempotent`（G35b-1）：`e∘e = e ⟹ amp e = 1`。
- `compose_idempotent_eq_left` / `_eq_right`（G35b-2/3）：
  **幂等元必是双边单位元**。这是本轮最实质的新结构：幂等元不是
  「退化/吸收」，而是唯一可能的恒等；结合 `idempotent_unique`
  （G35b-4），任意模型中幂等元至多一个，且它若存在就是单位元。
- `exists_right_id_of_idempotent`（G35b-5）：幂等元本身即右作用元，
  给 G5 `no_layer_when_idempotent` 一个直接的结构解释。

### §20.2 有限载体：单位根与因果层不可能（G35c/G35d，全部 A 档）

- `exists_identity_of_fintype`（G35c-1）：`[Fintype C] [Nonempty C]` +
  `AxiomC` ⇒ **存在双边单位元**。证明只用消去律与
  `Finite.injective_iff_surjective`（「有限可消幺半群是群」的弱形式），
  不引入 `Group` 类型类、不引入 `ZMod`。
- `not_no_right_id_of_fintype`（G35c-2）：有限模型上「无右作用元」
  为假 ⇒ 由 G34-pre，**有限载体上不存在因果层**。这与 G7 的有限半群
  幂等元论证是两条独立路径：本条只经振幅层的消去律。
- `amplitude_is_root_of_unity_of_fintype`（G35d-4）：有限载体 +
  `AxiomC` ⇒ 每个振幅都是单位根（`∃ n>0, amp α ^ n = 1`）。
  机制：在 `C` 内对幂 `compPow` 做鸽笼得 `α^i = α^j`，取振幅、
  写 `j = i + (j-i)`、对非零 `amp α ^ i` 消去。
- `fintype_amplitude_structure`（G35d-5）：上述三条的结构总结。

**这闭合了 §19.4 的「一般 `n` 有限载体版本」——不是补 `ZMod n`
特例，而是任意有限载体的定理；因此 `Bool`（G33）只是实例。
`ZMod`/代数塔的工具层阻塞（§18.5）被绕开，不再是未解决项。

### §20.3 G36：振幅守恒映射的刚性（A 档）

- `amplitude_preserving_map_injective`（G36a）：若 `π : C → C'` 使
  `amp' (π α) = amp α`，则 `π` 必为单射（不要求 `π` 保 `compose`）。
- `amplitude_preserving_surjective_bijective`（G36b）：再加满射 ⇒ 双射。
- `no_amplitude_merging`（G36c）：不存在合并两个不同振幅标签的映射。

**结论（对 V1 A2 RG 流的最小翻译）**：任何「保持振幅标注」的粗粒化
都退化为重标号（双射），不能减少状态数。这与 G31/G32（见证模型上
满射自同态 = 恒等）互补：那条限制在**同载体自同态**，本条对任意
**跨载体映射**成立，且不需要 `compose` 保持。RG 若要非平凡，必须
不保持振幅标注——这一点现在有了精确的否定形态。

### §20.4 仍未解决（滚动更新）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| 任意 AxiomA 模型的 AxiomC 空间完整分类 | **未做** | 由「无结构信息」降为「结构约束已完整（消去/幂等=单位/有限⇒挠）」；集合级枚举仍开放 |
| G28 双射的推广 | **未做** | 无变化 |
| 有限载体 AxiomC 的一般 `n`（`ZMod n`）版本 | **已闭合（A）** | 升级为任意有限载体（G35d），不再需要 `ZMod` 塔 |
| 多载体有色表示 | **未做** | 无变化（C 方向） |
| V1 A5 测度刚性 / A1 全息涌现 / A3 纠缠熵 / 观察者层 | **C** | 无变化；G36 只给「保持振幅 ⇒ 无粗粒化」的最小翻译，不是完整 A5 |

### §20.5 构建验收

- 单模块：`lake build CSQIT_V1Bridge.AmplitudeStructure` 成功，0 error，
  计时重建 **255s**（2 轮修复迭代：`mul_left_cancel₀` 的 `M₀ := ℂ`
  显式化、幂等元↔单位元方向）。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2355 jobs**，0 error。
- 零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` 与既有
  V1Bridge 文件零改动（`lakefile.lean` 追加 1 行 root）。

### §20.6 Commit 日志

- （本轮）`G35-G36: amplitude layer algebraic structure and coarse-graining rigidity`

---

## §21 第二十一轮（2026-11-08）：因果层可脱离振幅层独立存在（G37）

上一轮回答的是「有限载体上两者不可兼得」（G35c-2）。本轮补上
独立性图谱的另一侧：**存在只有因果层、没有振幅层的模型**。新增模块
`CSQIT_V1Bridge.LayerIndependence`，零新增 axiom、零 sorry，
不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件。

### §21.1 构造

载体 `NeList = {l : List Bool // l ≠ []}`，`compose = 拼接`，
输入恒 `[]`、输出恒 `()`。三条事实：

- `neList_no_right_id`（G37a）：拼接没有右作用元。
  证明只用长度：`x ++ y = x ⟹ x.length + y.length = x.length ⟹ y = []`，
  与非空性矛盾。
- `neList_no_axiomC`（G37b）：该模型 `AxiomC` 空间为空。
  机制：`AxiomC` 的振幅是到单位圆的单射乘法同态，故
  `amp (a∘b) = amp a * amp b = amp b * amp a = amp (b∘a)`，
  单射迫使 `a∘b = b∘a`（交换性）。取 `[true]` 与 `[false]`，
  两种拼接次序不同 ⇒ 矛盾。**交换性由振幅层反传到非交换模型。**
- `neList_causal_without_amplitude`（G37，主结论）：
  该模型同时满足「`AxiomC` 空间为空」与「存在相容严格偏序
  （反自反 + 传递 + 相容）」。后半句由 G34-pre + G34a 直接实例化。

### §21.2 独立性图谱（三态，全部 A 档）

| 模型 | 振幅层 | 因果层 | 证据 |
|---|---|---|---|
| `Bool`（有限、有单位元） | 存在 | **不存在**（G35c-2 / G7） | G33 + G35 |
| `NeList`（无限、非交换、无右作用元） | **不存在**（G37b） | 存在（G37） | 本轮 |
| 见证模型（无限、交换、无右作用元） | 存在 | 存在且唯一（G34） | G24 + G34 |

**边界（不夸大）**：这里的「因果层」指 G34 意义上的**相容严格偏序
子结构**（反自反/传递/相容），不是 `V1CausalAmplitudeLayer` 复合类型；
后者按定义含 `AxiomC` 与 `phase_compat`，因此在 `NeList` 上按定义
不存在。可主张的是：**V1 的因果性内容与振幅内容在 v23 上逻辑独立，
可分别实现，也可同时实现（见证模型）**；不可主张「完整 V1 层在无
振幅模型上存在」。

### §21.3 仍未解决（滚动更新）

| 项 | 档位 | 本轮变化 |
|---|---|---|
| 任意 AxiomA 模型的 AxiomC 空间完整分类 | **未做** | 无变化 |
| G28 双射的推广 | **未做** | 无变化 |
| 多载体有色表示 | **未做** | 无变化（C 方向） |
| V1 A5 测度刚性 / A1 全息涌现 / A3 纠缠熵 / 观察者层 | **C** | 无变化 |

### §21.4 构建验收

- 单模块：`lake build CSQIT_V1Bridge.LayerIndependence` 成功，0 error
  （3 轮修复迭代：`AxiomA` 实例化、`neAppend` 与 `A.compose` 的
  defeq 改写、字面列表等式被 `simp` 归约成 `False`）。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2356 jobs**，0 error。
- 公理核验（`#print axioms`）：G37a/G37b/G37 仅依赖
  `[propext, Classical.choice, Quot.sound]`，零 sorryAx、零新增公理。
- `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件零改动
  （`lakefile.lean` 追加 1 行 root）。

### §21.5 Commit 日志

- （本轮）`G37: causal layer realizable without any amplitude layer (NeList model)`

---

## §22 第二十二轮（2026-11-08）：振幅对组合的刚性（G38–G40）

上一轮（G37）只给出了独立性图谱的一侧（因果层可脱离振幅层）。
本轮补上相反方向的结构事实，并回答「因果性由什么决定」的最后
一块：**只要 `AxiomC` 存在，`compose` 与整个因果层就是振幅场的
函数**。新增模块 `CSQIT_V1Bridge.AmplitudeRigidity`，零新增 axiom、
零 sorry，不修改 `CSQIT_W1` / `CSQIT_Enhanced` 与既有 V1Bridge 文件。

### §22.1 G38：振幅决定组合（全部 A 档）

`AxiomC.amplitude` 是到单位圆的单射幺半同态（`comp_rule` +
`amplitude_injective`），因此组合层没有超出振幅标签的自由度：

- `compose_eq_iff_amplitude_mul`（G38a）：
  `x∘y = x'∘y' ⟺ amp x · amp y = amp x' · amp y'`。
- `compose_forced_by_amplitude`（G38b）：若 `amp z = amp x · amp y`
  则 `z = x∘y`——组合元素被标签乘积唯一钉死。
- `compose_eq_of_same_amplitude`（G38c）：同一载体上两个
  `AxiomA + AxiomC` 结构，若振幅函数相同，则 `compose` 完全相同。
  这**不需要** `input`/`output` 相同；被钉死的只是 `compose`。
- `oneStepReach_eq_of_same_amplitude`（G38d）：振幅相同 ⇒ G34 的
  单步可达关系 ρ 完全相同，故因果层的候选序空间也相同。

语义：`AxiomC` 模型就是「单位圆子半群经 `amplitude` 搬运」。结合
G20（同一 `compose` 上可有两个不同振幅），可知 `compose` 与
`amplitude` 的不对称性：**振幅决定组合，组合不决定振幅**。

### §22.2 G39：因果层的纯振幅判据（全部 A 档）

- `compose_eq_left_iff_amplitude_eq_one`（G39a）：
  `x∘y = x ⟺ amp y = 1`（对任意 x, y，无模型假设）。
  右作用元恰是「振幅为 1」的元素；这同时统一了
  `phase_zero_implies_right_id`（相位 0 ⇔ 振幅 1）与 G35b
  （幂等元 ⇒ 振幅 1 ⇒ 双边单位元）。
- `exists_compatible_order_iff_amplitude_ne_one`（G39b）：
  **存在相容严格偏序 ⟺ 1 不在 `amplitude` 的值域里**。
  这是 G34-pre 与 G39a 的合成，把组合条件「无右作用元」换成
  可直接检查的振幅条件。
- `compatible_order_exists_iff_of_same_amplitude`（G39c）：
  振幅相同 ⇒ 两层模型要么都承载因果层，要么都不承载。

### §22.3 G40：独立性图谱补全（2×2 四格全有见证，A 档）

- `add_no_causal_layer`（G40a）：`addModel`（`compose a b = a+b`）
  上 `0` 是右作用元，故无相容严格偏序。
- `add_amplitude_without_causality`（G40b）：加法模型**无限载体、
  振幅层非空、因果层不存在**——排除「因果缺失是有限性造成的假象」。
- `leftAbsorbing_no_amplitude_no_layer`（G40c）：左吸收模型
  （`compose a b = a`）振幅层为空、因果层也不存在（第四格）。

| 模型 | 载体 | 振幅层 | 因果层 | 证据 |
|---|---|---|---|---|
| `Bool` | 有限 | 有（±1） | 无 | G33 + G35c-2 |
| `addModel` | 无限 | 有 | **无** | G40 本轮 |
| `NeList` | 无限 | **无** | 有 | G37 |
| `leftAbsorbingAxiomA` | 无限 | **无** | **无** | G40 本轮 |
| 见证模型 | 无限 | 有 | 有且唯一 | G24 + G34 |

### §22.4 对两个核心问题的更新

| 问题 | 上一轮状态 | 本轮更新 |
|---|---|---|
| 因果偏序能否不新增公设导出？ | G1 否定 + G34 唯一性二分 | **结论细化，不推翻 G1**：由五字段**统一**导出仍不可能（含无 `AxiomC` 的模型）。但**在 `AxiomC` 模型上，因果层的全部候选关系与存在性都是振幅场的函数**（G38d/G39b/c，A）。存在性判据 = `1 ∉ range(amplitude)`。 |
| 因果性与振幅层能否独立架在 v23 上？ | G37：可分别实现（三态） | **独立性是单向的**：振幅 ⇒ compose ⇒ 因果层（G38/G39）；因果 ⇏ 振幅（G37 的 `NeList`）。2×2 四格均有见证（G40）。不存在「因果层携带超出振幅的信息」的 AxiomC 模型。 |

### §22.5 边界（不夸大）

1. **G38c 只钉死 `compose`**，不涉及 `input`/`output`。它与 G20
   （同 compose、不同 amplitude）不矛盾：两个方向分别是「振幅 ⇒
   组合」为真、「组合 ⇒ 振幅」为假。
2. **G39b 不是「因果性已从公设导出」**：它仍是条件于 `AxiomC`
   的模型内定理。无 `AxiomC` 的模型（`NeList`）上因果层照样存在，
   因此五字段统一导出仍被 G1 否定。
3. **G40 是四格见证，不是分类**：每格给一个具体模型；「哪些模型
   落在哪一格」的完整刻画未做。
4. **V1 A5/测度刚性仍为 C**：本轮只把「因果层 = 振幅场的函数」
   做实，没有触及路径积分测度、Pachner 不变性或同构类求和。

### §22.6 构建验收

- 单模块：`lake build CSQIT_V1Bridge.AmplitudeRigidity` 成功，
  0 error，242s。
- 全量：`LAKE_JOBS=1 lake build`（单进程）成功，**2357 jobs**，0 error。
- 公理核验（`#print axioms`）：全部新定理仅依赖
  `[propext, Classical.choice, Quot.sound]`；`add_no_causal_layer`
  更少（`[propext, Quot.sound]`）。零 sorryAx、零新增公理。
- `git diff --ignore-cr-at-eol --numstat -- CSQIT_W1 CSQIT_Enhanced`
  输出为空；既有 V1Bridge 文件零改动（`lakefile.lean` +1 root）。

### §22.7 Commit 日志

- （本轮）`G38-G40: amplitude determines composition and causal layer (2x2 independence table completed)`


## §23 第二十三轮（2026-11-08）：AxiomC 的幺半群刚性精确来源（G41）

### §23.1 动机

G14（compose 交换）、G26（障碍判据）、G35（消去律 + 有限载体障碍）、
G38（compose 被 amplitude 钉死）、G39（因果层振幅判据）这些结论
此前都在 **完整 AxiomC**（四字段：amplitude + norm_one + comp_rule +
amplitude_injective）上证明。

**核心问题**：这些幺半群结构性质到底来自 AxiomC 的哪个/哪些字段？
norm_one（单位模约束，即 `‖amp α‖ = 1`）到底是不可替代的结构公设，
还是一个可以单独剥离的值域约束？

### §23.2 WeakAxiomC 的定义（G41a-0，无新增公设）

**WeakAxiomC** 保留 AxiomC 的三个字段：
- `amplitude : C → ℂ`
- `comp_rule`（组合振幅 = 振幅乘积，即 `amp (α∘β) = amp α * amp β`）
- `amplitude_injective`（单射）
- `amplitude_ne_zero`（显式加上；从 norm_one 推出但在此作为独立前提）

**去掉的**：`norm_one : ‖amp α‖ = 1`——把 amplitude 的值域从 U(1)
（单位圆）放宽到 ℂ*（全体非零复数）。

### §23.3 核心定理（全部 A 档）

**G41a（弱 compose 交换）**：`comp_rule + injective + mul_comm`
无条件推出 compose 交换。证明中**完全不涉及 amp ≠ 0**（只比相等），
更不涉及 norm_one。

**G41b-e（弱消去律与幂等元判据）**：`comp_rule + injective + amp ≠ 0`
推出：
- 幂等元 `e∘e = e` 必映到 1（G41b）
- 至多一个幂等元（G41c）
- 左消去律 `α∘β = α∘γ ⟹ β = γ`（G41d）
- 右消去律 `α∘β = γ∘β ⟹ α = γ`（G41e）

**G41f（弱吸收元障碍）**：非平凡载体上（`[Nontrivial C]`），
`comp_rule + injective + amp ≠ 0` 推出无左/右吸收元（G41f-1/2/3）。

**G41（总结定理）**：一条 statement 打包上述全部核心结论：
WeakAxiomC 模型上 compose 满足——交换、双消去律、幂等元唯一且必映到 1。

**G41h-j（G38/G39 的 WeakAxiomC 版本）**：原 G38（compose 被 amplitude
钉死）和 G39（因果层纯振幅判据）在 WeakAxiomC 上原样成立，证明
不需要 norm_one。

**AxiomC 自动满足 WeakAxiomC**（instance `axiomC_implies_weakAxiomC`）：
`norm_one` 推出 `amplitude_ne_zero`（|amp|² = 1 > 0），所以任何完整
AxiomC 模型也是 WeakAxiomC 模型。

### §23.4 信息增益

**norm_one 不影响 compose 结构**。AxiomC 对 compose 的全部约束
（交换 + 可消 + 幂等元唯一 + 无吸收元 + 有限载体障碍）完全来自
`comp_rule + amplitude_injective + amp ≠ 0`。

norm_one 是纯的值域约束——它把 amplitude 值域限定在单位圆 U(1)，
但不影响 amplitude 如何约束 compose 的幺半群结构。即便 amplitude
允许取到任意非零复数（ℂ*），compose 仍然是交换、可消、幂等元
唯一、无吸收元。

这把 "AxiomC 的结构刚性来自四个字段" 精确收缩为
"来自三个字段（去掉 norm_one）"。

### §23.5 边界

1. **norm_one 独有的性质**（仍成立于完整 AxiomC 但不成立于 WeakAxiomC）：
   - 值域是单位圆 U(1)（不是 ℂ*）
   - additive/witness 模型的 amplitude 参数化 `c^(n+1)` 形式（c ∈ U(1)）
   - 有限载体上振幅为单位根（G33 中 Bool 的 amplitude）
   这些性质在 WeakAxiomC 上不成立，正是"norm_one 是额外值域约束"的证据。

2. **AxiomC 存在性充要条件仍未闭合**：G26 给了障碍（必要条件），
   G27/G24 给了加法/witness 模型的完全分类。但一般交换、可消、
   无吸收元、无幂等元的幺半群上是否一定存在 AxiomC——这涉及
   交换幺半群的表示理论，超出本轮范围。

3. **G40 四格完整分类**仍未闭合（G41 没碰这个问题）。

4. **V1 A1/A2/A5** 仍为 **C**。

### §23.6 构建验收

- 新增模块 `CSQIT_V1Bridge/AxiomCRigidity.lean`（单文件、约 270 行）
  + 5 行 lakefile 改动（末尾追加 root）
- 新模块 0 sorry、0 axiom
- `LAKE_JOBS=1 lake build` 全量 **2358 jobs**（+1）、0 error
- `#print axioms` 新定理仅依赖 `[propext, Classical.choice, Quot.sound]`
- 既有 CSQIT_W1 / CSQIT_Enhanced / 既有 V1Bridge 文件 **零改动**

### §23.7 Commit 日志

- （本轮）`G41: AxiomC monoid rigidity comes from comp_rule + amplitude_injective + amp≠0 (norm_one is pure value-range constraint)`

---

## §24 第二十四轮：见证模型泛性质、v23 有限模型接口、因果序导出谱（G42–G44）

### §24.0 本轮定位

上一轮（G41）终点：AxiomC 的幺半群刚性来自三字段；四个未解决项为
AxiomC 存在性充要条件、G40 四格分类、V1 A1/A2/A5。

本轮不再重复「振幅 → compose」的模型内刚性，转向两个此前只在抽象
模型上回答过的问题：

1. **V1 的组合链本身是什么范畴对象？**（G42）
2. **V1 的因果层与振幅层能否架在 v23 的真实有限模型上？**（G43）
3. **因果序的「导出谱」是否闭合到最大元？**（G44）

三问全部给出 A 档结论；其中两个是否定性结论。

### §24.1 G42：见证模型的泛性质（A 档）

新增模块 `CSQIT_V1Bridge/FreeModel.lean`。

| 定理 | 内容 | 档位 |
|---|---|---|
| `composePow_add` | `g^(a+b+1) = g^a ∘ g^b`（纯结合律） | A |
| `witnessHom_classification` | 任意 `φ : ℕ → C` 满足 `φ(a+b+1)=φa∘φb` ⟹ `φ n = (φ 0)^(n+1)` | A |
| `witnessHom_iff_composePow` | 上述为充要条件 | A |
| `exists_witnessHom_of_element` | 每个 `g : C` 都实现一个同态 | A |
| `witnessHom_unique_of_zero` | 同态由 `φ 0` 唯一决定 | A |
| `composePow_amplitude` | 目标 AxiomC 时 `amp(g^(n+1)) = amp(g)^(n+1)` | A |
| `witnessHom_amplitude` | 沿同态 `amp(φ n) = amp(φ 0)^(n+1)` | A |
| `witnessHom_not_injective_periodic` | 非单射同态必周期（有限像） | A |

**结构性结论**：

- 见证模型 `(ℕ, a+b+1)` 是 v23 签名下的**单生成元自由半群**：
  `n ↦ n+1` 把它同构到 `(ℕ⁺, +)`。`Hom(见证模型, C) ≃ C`。
- 任意 RG 流的振幅是**单参数指数**，生成元相位决定整条流。
- RG 像二分：无限载体上的 compose-同态必为单射；丢信息的流只能
  落在有限（周期）像上。与 G36（保振幅满射 ⇒ 双射）互补。

**边界**：G42 不涉及 `input`/`output`（AxiomA 已强制输入为空、
输出取后者），因此分类的是 compose 层，不是完整五字段层。

### §24.2 G43：v23 有限循环模型上的层判定（A 档，含否定）

新增模块 `CSQIT_V1Bridge/V23Interface.lean`。

首次把 v23 的**真实模型**（`Fin 7`、`Fin 8`，compose = 模 n 加法）
接入 W1 的 `AxiomA / AxiomC` 签名：

| 定理 | 内容 | 档位 |
|---|---|---|
| `instAxiomAFin` | `Fin n` 的循环 compose 满足全部 AxiomA 条款 | A |
| `instAxiomCFin` | 复用增强层 `cyclicAmplitude` 满足全部 AxiomC 条款 | A |
| `fin_zero_right_absorbing` | `0` 是右作用元（必要条件失效） | A |
| `fin_no_causal_layer` | `Fin n` 上**不存在** V1 因果-振幅层 | A（否定） |
| `v23Finite_amplitude_without_causality` | 振幅层可架 ∧ 因果层不可架 | A |
| `fin7_/fin8_...` | 两个 v23 主体实例的具体判定 | A |
| `v23Finite_layer_requires_infinite` | 层存在 ⟹ 载体无限 | A |

**判定**：这不是 D 档「v23 与 V1 冲突」，而是——**振幅层可以作为
独立结构层架在 v23 有限模型上（建设性），因果层不能（否定性）**。
机制是 G7：有限半群必有幂等元，幂等元与 `compat` 冲突。此前
`no_layer_of_fintype` 只在注释里声称「在 Fin 7 上恒为空」，本轮
补上了 `Fin 7 / Fin 8` 的 `AxiomA + AxiomC` 实例与实例化证明。

**边界**：`Fin n` 上的 `AxiomC` 依赖增强层既有 `cyclicAmplitude`
三条款，不含新数学；G43 不讨论 `totalClosure = 420` 的素基底结构
本身，只讨论其有限循环编织模型。

### §24.3 G44：因果序导出谱的闭合（A 档，否定式）

新增模块 `CSQIT_V1Bridge/OrderMaximality.lean`。

| 定理 | 内容 | 档位 |
|---|---|---|
| `no_upper_bound_of_opposite_edges` | 方向相反的两条边排除一切共同上界（纯序论） | A |
| `no_maximal_compatible_order` | 相容序集合**无最大元**（存在反向边时） | A（否定） |
| `pair_two_compatible_orders_opposite` | 乘积模型上有两条方向相反的相容严格偏序 | A |
| `not_universally_total` | 「纯 AxiomA ⇒ ρ 全序」为假（乘积模型反例） | A（元定理） |

与 G34 合并，因果序问题完全闭合为五格表：

| 问题 | 答案 | 档位 |
|---|---|---|
| ρ 是否由 compose 导出？ | 是，定义性导出，无需公设 | A |
| 是否有典范最小相容序？ | 有，即 ρ | A |
| 是否唯一？ | 仅当 ρ 全序 | A |
| 是否有典范最大相容序？ | 一般没有 | A |
| 全序性能否普遍导出？ | 不能（乘积模型反例） | A |

**直接回答**：因果偏序**可以**从现有结构导出，但只能导出**最小的
那一个（ρ）**；不能导出唯一的那个，也不能导出最大的那个。
「唯一导出」等价于额外假设 ρ 全序——这已不在 `AxiomA` 签名内。

### §24.4 与 V1 历史主张的对照（重要）

据 `D:\CSQIT历史脉络\21_第一代理论结构清点.md` §4.1 的史料：

- V4.0 公理 A1.1 原文声称「因果性由 operad 结构**自动保证，无需额外
  假设**」（F11 L121）。
- 该断言在 V4.0 **未被证明**；V7.1.1 把它降级/提升为**公理 3
  （因果性）**，等于承认它不是免费的。

本轮 G44d 给出这条历史降级的**形式化根据**：

> 不存在「纯 AxiomA（operad 组合签名）⇒ 因果序全序」的普遍定理；
> 乘积模型是 A 档反例。

因此 V4.0 的「自动保证」在抽象签名下为**假**，V7.1.1 的降级是
**必要的**，不是保守化措辞。这是本轮最重要的历史-形式化交叉结论。

- V4.1 进一步声称作用量 `S` 只依赖因果集的「偏序同伦类」。
  G44b/G44c 表明：相容序集合一般**无最大元**，且可含方向相反的边，
  所以「偏序同伦类」不是一个能从 operad 数据唯一确定的典范对象；
  该主张至多属于 C 档（诠释假设），不是可导出结论。
- V1 A1.2（全息涌现，近似等距函子）与 A1.3（路径积分/测度）本轮
  未触碰，仍为 **C**；A5（测度刚性）仍为 **C**。

### §24.5 边界与未解决（更新）

1. **AxiomC 存在性充要条件**仍未闭合（仍需交换幺半群表示理论）。
2. **G40 四格完整分类**仍未闭合。
3. **V1 A1/A2/A5** 仍为 **C**。
4. G42 只分类 compose 层；把 `input/output` 一并纳入的「完整同态」
   未定义。
5. G43 的 `Fin n` 实例只覆盖循环编织；素基底 × 闭包 × Ω 和的
   非循环部分未接入。
6. **外部并发**：本轮期间检测到工作区存在非本轮的外来改动：
   7 个 `CSQIT_W1` 文件被改为 docstring-only（删除「W1 严格」标签），
   且 `CSQIT_Enhanced/PeriodicTable.lean` 处于未跟踪状态。
   注意：`PeriodicTable` 的 lakefile root **早在 `cd0ab55` 就已存在**，
   不是本轮或该会话新增；该文件从未被 git 跟踪。这些改动未由本轮
   提交、也未由本轮回退；全量构建的 job 数可能因此漂移。

### §24.6 构建验收

- 新增 3 个模块：`FreeModel.lean`、`V23Interface.lean`、
  `OrderMaximality.lean`；`lakefile.lean` 追加 3 个 root。
- 3 个模块均单模块 0 error、0 sorry、0 axiom。
- `#print axioms`：仅 `[propext, Classical.choice, Quot.sound]`。
- 既有 `CSQIT_W1` / `CSQIT_Enhanced` / 既有 V1Bridge 文件**零改动**
  （外部会话的改动不属于本轮）。
- 全量 `LAKE_JOBS=1 lake build` 结果见 §24.7；若因外部并发导致
  失败，原始报错逐字记录。

### §24.7 构建与并发记录

- G42 单模块：通过（0 error）。
- G43 单模块：通过（0 error）。
- G44 单模块：通过（0 error）。
- 首次后台全量构建遇到 `CSQIT_V1Bridge.CausalSetWitness` 失败，
  但该文件本轮未改动；同时检测到另一会话正在重写 7 个 W1 文件，
  判定为**并发 olean 竞争**，已停止本轮后台构建并改为单进程重跑。
- 单进程全量构建（外部改动为 docstring-only）：
  `Build completed successfully (2361 jobs)`，0 error。
  末段日志：
  ```
  ⚠ [2359/2361] Built CSQIT_V1Bridge.OrderMaximality (148s)
  ✔ [2360/2361] Built CSQIT_V1Bridge.AmplitudeRigidity (147s)
  Build completed successfully (2361 jobs).
  ```
  （`⚠` 为本轮代码的一处 unused variable 警告，已随后清除；
  重编该模块后仍残留一条 `OrderUniqueness.lean:249:42: unused variable z`，
  该文件属既有 G34 轮次代码，按「既有声明不动」纪律未作修改。）
- 说明：由于外部会话把 7 个 `CSQIT_W1` 文件改为 docstring-only，
  W1 与下游 21 个 V1Bridge 模块的 olean 缓存全部失效并重编，
  故本轮全量构建耗时显著长于历史轮次（单进程串行，总时长约 70 分钟）。

### §24.8 Commit 日志

- `G42: witness-model universal property Hom(witness,C) ~ C, amplitude single-parameter form, RG image dichotomy`
- `G43: v23 Fin-n cyclic models instantiate AxiomA/AxiomC; amplitude layer realizable, causal layer provably absent (A)`
- `G44: causal-order export spectrum closed — minimal rho always, unique only if total, no maximal order (A)`

## §26 第二十六轮（2026-11-11）：G38/G39 结构化收口 —— 结论是「已经到顶」

（注：第二十五轮 `CSQIT_LayerCuts` 未在本文件登记，本节按代码注释中的轮次编号为 26。）

新增单一模块 `CSQIT_Bridge/AmplitudeSemigroup.lean`（独立目录，只 import 既有模块）。
**零新增 axiom、零 sorry；`CSQIT_W1` / `CSQIT_Enhanced` / 既有 V1Bridge 文件零改动，
仅 `lakefile.lean` 追加 4 行 root。**

### §26.1 核查结论：结构定理早已成立，本轮不重复

开工前对既有 474 条声明做了逐条比对，结果如下——**本轮想要的每一条「结构定理」
都已有对应定理**：

| 目标 | 既有定理 | 位置 |
|---|---|---|
| `compose` 交换 | `compose_comm_of_axiomC`（G14） | `CSQIT_V1Bridge/StructuralLimits.lean:110` |
| 左/右可消去 | `compose_left_cancel` / `compose_right_cancel`（G35） | `CSQIT_V1Bridge/AmplitudeStructure.lean:57,69` |
| 幂两两不同 | `no_right_id_implies_powers_ne`（G18a） | `CSQIT_V1Bridge/PowerStructure.lean:103` |
| 振幅幂公式 | `amplitude_pow_eq_pow_amplitude`（G18c） | `CSQIT_V1Bridge/PowerStructure.lean` |
| 振幅无有限阶 | `amplitude_not_finite_order`（G19） | `CSQIT_V1Bridge/PowerStructure.lean:243` |
| 幂等 ⇒ 振幅 1 ⇒ 双边单位元 | `amplitude_eq_one_of_idempotent`（G35b）、`idempotent_unique` | `CSQIT_V1Bridge/AmplitudeStructure.lean:83,112` |
| 有限载体必有右作用元（⇒ 无因果层） | `no_right_id_implies_infinite` | `CSQIT_V1Bridge/CausalLayerSharpening.lean:273` |

因此「因果层 ⇒ 组合交换 + 可消去 + 载体无限 + 振幅全为无限阶」这四条强结论
**不是本轮新得**。初稿曾把其中五条重写一遍，比对后全部删除，以免把重复计入增量。

### §26.2 本轮实际增量（四条，均为 A 档）

| 定理 | 内容 | 性质 |
|---|---|---|
| `amplitude_embedding_unitCircle` | 单射 + 乘性 + `‖amp‖ = 1` 三条合一 | **汇总**，非新数学 |
| `amplitude_ne_one_iff_forall_pow_ne_one` | `1 ∉ amp(C)` ⟺ `amp(C)` 全为无限阶 | **合并**：正向即 G19，反向平凡 |
| `exists_compatible_order_iff_forall_pow_ne_one` | 因果层存在 ⟺ 全体振幅无限阶 | **G39 的充要形态** |
| `injective_amplitude_not_force_group` | `ℕ` 加法模型：单射但载体非群 | **新数学（反例）** |

辅助：`amplitude_norm_eq_one`（`‖·‖` 形式的单位圆归约，与 `Cuts.amplitude_normSq_eq_one` 同源）、
`amplitude_range_proper_of_no_one`（因果层 ⇒ 振幅像 ≠ `S¹`，因 `1` 缺失）。

### §26.3 载体自由度：能说什么、不能说什么

**能说（定理）**：`C` 作为 magma 同构于单位圆乘法群 `S¹` 的某个子半群，`compose` 就是
`S¹` 乘法经 `amp` 的搬运。于是「载体自由度」精确等于「`S¹` 的哪个子半群」这一个参数；
在这个参数之外，五字段 + AxiomC 不再留下任何自由度。

**证否的反向主张**：不是「子群」。`injective_amplitude_not_force_group` 给出 `ℕ` 反例
（单射、可消去、无逆元）。同时注意该反例**没有**因果层（`0` 使 `1 ∈ amp`），说明
「非群」与「有因果层」互不蕴含。

**不能说（诚实缺口，需要外部结构才可能说）**：
1. **闭性/维数分类**——「`S¹` 的闭子群只能是有限循环群或整个 `S¹`」是经典定理，
   但库中无拓扑、无闭包算子；本模块不引入，故不形式化。
2. **o-minimal / 可定义性**——这是对子半群类的**外在**限制，不是五字段的推论；
   要谈它必须先固定一个 o-minimal 展开，属元数学层，本轮不表态。
3. **离散/稠密二择**——同样需要拓扑；`S¹` 的子半群既可能稠密也可能离散，
   代数结构对此沉默。
4. `S¹` 实维数 = 1 是 **`S¹` 自身的属性**，不是从公理推出的「维数上限」。
   不得把 `amplitude_embedding_unitCircle` 读成「时空是一维」。

### §26.4 物理约束分级（不许把数学结论直接说成物理结论）

**L1 纯数学，可直接引用（A 档，已有定理）**
- 复合交换、可消去（G14/G35）；
- `amp(C) ⊆ S¹`，`C` ≅ `S¹` 子半群（§26.2）；
- 有因果层 ⟺ `amp(C)` 挠自由（§26.2）；
- 有因果层 ⇒ `C` 无限（`no_right_id_implies_infinite`）。

**L2 需额外假设才能成为物理陈述（每条写明假设是什么）**
- 「相位相加 = 时间演化/作用量叠加」：需假设 `G4` 的 `actionPhase : C → ℝ/2πℤ`
  就是物理作用量（单位 ℏ）。**代价**：`G4` 只把 `S` 定到模 `2π`，标度仍需外部固定；
  且「`S` 是作用量」是认同，不是定理（External）。
- 「无单位元 ⇒ 无闭路/无恒等演化」：需认同「`amp = 1` 的元素 = 物理上什么都不做的演化」。
  数学上 `amp = 1` 只等价于「该元是双边单位元」（G35b），物理读法属诠释（External）。
- 「载体无限 ⇒ 宇宙无限」：需认同 `C` = 物理事件集。数学上只证 `Infinite C`
  （且需 `Nonempty C`；空载体上空关系平凡相容，不构成因果层）。属 External。

**L3 必须新立公设，且本轮明确登记「不立」**
- **标度/量纲**：42 = `e1²−e3`、105 = `p2p3p4`、420、840、289 全是无量纲整数；
  任何通往物理量的映射都需要标度。`no_determiner` 已表明闭包值、群阶、`α⁻¹`
  都不由五字段决定，故标度**必然**是外部输入。要把它写成定理，必须新增一个
  显式标度字段（`def` 字段或定理前提），本轮**不新增**，只登记为 Free。
- **几何（时空/度规/FRW）**：库中无度规、无流形、无曲率张量。`Ω_Λ = 289/420`
  只是有理数编码值，不含任何几何内容。要谈 FRW 必须新增微分几何结构，
  属 B 前置定义工作；在现有结构上**不可证**，本轮登记为缺结构，不作「待形式化」。

### §26.5 构建与公理核验

- 单模块：`lake build CSQIT_Bridge.AmplitudeSemigroup` 成功（**2194 jobs**，单进程）。
- 公理核验（`#print axioms`，临时文件已删除）：7 条定理全部只依赖
  `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`、无自定义 axiom。
- 全量 `lake build` 在本轮前一次为 **2389 jobs 0 error**（含 §2 标注清理）；
  本模块并入后由下一次全量构建复核。



