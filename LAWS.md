# LAWS · CSQIT v23.0.0 定律总表（第七轮，2026-11-05）

> 工作区：`D:\CSQIT-v23-fix`。本文件是前六轮形式化探索的**总收敛**：
> 把全部已证定理提炼为定律清单，并按"科学界最高标准"给出每条定律的证据链。
>
> **"无可辩驳"的操作定义**（本文件对每个字负责）：
> 1. 每条定律挂在**机器验证的 Lean 定理**上（Mathlib v4.x，内核逐条检查证明项）；
> 2. 每条定理经**公理审计**（[AxiomAudit.lean](CSQIT_W1/AxiomAudit.lean) 的
>    `#print axioms`）：依赖的公理只有 Lean/Mathlib 标准三条
>    `propext`（命题外延性）、`Classical.choice`（经典选择）、`Quot.sound`
>    （商良构）——经典数学的公共基础；**零 `sorryAx`**（无占位符、无未证断言）；
> 3. 陈述严格分层：**定律层**（已证）与**非定律层**（定义选择 / 诠释假设）
>    分表登记，绝不把定义选择冒充为定律，绝不把模型内定理冒充为物理结论。

---

## 一、证据分层标准

| 层 | 含义 | 本文件记号 |
|---|---|---|
| **定律层** | Lean 已证定理 + 公理审计通过（零 sorryAx） | 【定律】 |
| **定理子步** | 在某定义之上已证的恒等式/计算（定义本身是选择，计算是真推导） | 【子步】 |
| **定义选择** | 框架内自由取值的 def（有 no_determiner 级独立性定理证明其不可由基本公理推出） | 【选择】 |
| **诠释假设** | 模型 → 物理宇宙的映射、物理动机语词（DETERMINACY 假设 1–7） | 【诠释】 |

**诚实声明**：以下定律是**形式模型（ℕ 分解结构 / CompilerAxiom 公理类 / 闭包系统）内的定理**。
它们在模型内无可辩驳；"模型适用于物理宇宙"永远是【诠释】层，本文件不为它背书。

---

## 二、定律总表

### A. 分解结构层：宇宙不可无限分解，终止于原子（第六轮）

| # | 定律 | 形式化定理 | 陈述（精确形式） | 依赖 |
|---|---|---|---|---|
| A1 | **不可无限分解** | `IndependenceCheck.no_infinite_decomposition` | 不存在无穷序列 f，满足 f 0 ≥ 2 且每步 f(i+1) ∣ f(i)、f(i+1) ≥ 2、f(i+1) < f(i)。任何"每个复合体给出更小非平凡因子"的分解链必终止，链长 ≤ f 0 − 1 | 无（ℕ 良基性，全局真证明） |
| A2 | **原子可达** | `IndependenceCheck.exists_prime_factor_ge2` | 每个 n ≥ 2 都有素因子 p（p ∣ n，p ≤ n）：分解链的终点恰是素原子 | 无（Mathlib `primeFactorsList`） |
| A3 | **原子层固定（算术基本定理）** | `IndependenceCheck.prime_factorization_unique` | 素分解在置换意义下唯一：`List.prod l = n ∧ l 全素 → l ~ n.primeFactorsList`。分解结果不依赖分解路径 | 无（FTA 全局定理） |
| A4 | **基础层的最小原子刻画** | `IndependenceCheck.prime_lt_7` | 小于 7 的素数恰为 2、3、5 | 无 |
| A5 | **基底落在原子层上** | `IndependenceCheck.mkBase_slots_are_atoms` | 理论基底 (2,3,5,7) 四槽位全为素数（结合 D5：且是素数基底类的字典序最小解） | 依赖 A4 的"最小原子"视角【诠释：为何取前四素数】 |

**印证**：用户命题"宇宙不可无限分解"在形式模型内**已证**；"物理宇宙不可无限分解"是诠释映射
（DETERMINACY 假设 7），如实分离。

### B. 决定性/独立性层：基本公理不决定结构常数（第一~三轮）

| # | 定律 | 形式化定理 | 陈述（精确形式） | 依赖 |
|---|---|---|---|---|
| B1 | **公理类不唯一决定结构** | `IndependenceCheck.instances_differ` | 同一载体 (ℕ,ℕ) 上存在两个不等实例满足 CompilerAxiom 全部五字段（compose=加法 vs 左投影） | 无 |
| B2 | **决定函数不存在（强独立性引理）** | `IndependenceCheck.no_determiner` | 若模型族内五字段相同而值不同，则不存在 f : CompilerAxiom → V 使 f(字段)=值对全族成立——"该值不是五字段的任何函数" | 无 |
| B3 | **群阶 12/60/168 逐槽自由** | `order12/order60/order168_not_determined_by_fields` | 三个群阶槽位各自：换参值变（420→5460/5124/5070）、五字段不变 ⇒ 群阶取值是定义选择 | B2 |
| B4 | **闭包值 420 自由** | `IndependenceCheck.closure_not_determined_by_fields` | 420 不是五字段的任何函数（⇒ totalClosure = 420 的地位是"定义选择 + lcm 计算子步"） | B2 |
| B5 | **bridge 250/9、α⁻¹、64、H₀ 同理自由** | `bridge/alpha_inv/level64/hubble_not_determined_by_fields` | 各常数的取值（连同其公式形式）均不被五字段公理约束 | B2 |

**印证**：用户命题"基本规律对集合间以及合集/全集的影响变小"的形式对应——
基本公理**不直接决定**全集层取值（B4），全集层由集合层规则（lcm/2）作用于个体值而得（E3）。

### C. 唯一性层：给定输入后结构值被强制（第三轮）

| # | 定律 | 形式化定理 | 陈述 | 依赖 |
|---|---|---|---|---|
| C1 | **42 = e₁²−e₃ 强制** | `forty_two_unique_of_base` + `QuantumCorrection.e1_sq_sub_e3_eq_p1p2p4` | ∀ 基底=(2,3,5,7) 的模型，e₁²−e₃=42；且该恒等式成立 | 基底取值（A 组） |
| C2 | **420/840/289/8/105 强制** | `totalClosure/eight_forty_unique_of_orders`、`two_eighty_nine/eight_unique_of_base`、`one_o_five_unique_of_base` | 给定群阶/基底输入，各结构值唯一确定 | 输入取值 |
| C3 | **最小基** | `canonicalClosure_minimal_basis`（含 drop12/drop60/drop168 判定） | {60,168} 是 420 的最小子基：去 12 值不变，去 60/168 值变 | 定义链 |

### D. 解集结构层：基底不是任意猜的，有刻画（第四~五轮）

| # | 定律 | 形式化定理 | 陈述 | 依赖 |
|---|---|---|---|---|
| D1 | **二次方程刻画** | `nat_quad_char`、`quad_char_int`、`satisfiesQ_iff_nat_add` | e₁²−e₃=a·b·d ⟺ 一次项系数 (b+c+d+1)·N = a·b·d + N² 的整数二次方程有解（N=a+b+c+d） | 无 |
| D2 | **Vieta 无穷链** | `vieta_partner`、`a_le_abs_K_plus_abs_M` | 每个解有 Vieta 伴侣解（换第一分量），且伴侣有界 ⇒ 全局解集不有限（含 60·3·5·7、17·2·7·3 等域外解实例） | D1 |
| D3 | **有限枚举** | `solsUpTo_12_eq`、`primeSolsUpTo_12_eq` | [1,12]⁴ 内恰 36 解 7 族；其中素数解恰为 (2,3,5,7) 的 6 个排列 | decide（有限可判定） |
| D4 | **素数类最小解（全局）** | `prime_solution_lex_min`、`no_sol_22/232/233/235_small` | 满足 e₁²−e₃=p₁p₂p₄ 的**素数**四元组中，(2,3,5,7) 是字典序最小解（全局定理，无范围限制） | D1 |
| D5 | **基底 = 最小素数解** | `satisfiesQ_iff_weaving`、`mkBase_is_min_prime_solution` | 编织基底满足恒等式 ⟺ 满足 D1 的二次方程；mkBase 在素数基底类中取到最小解 | D4 |
| D6 | **Ω-和的结构** | `frac_sum_eq_one_iff`、`altOmegaSum_eq_one_iff`、`omega_sum_one_with_N_ne_420` | ∑dᵢ/L=1 ⟺ 初等对称多项式恒等式；和为 1 的 N 不唯一（420 是其中之一） | 无 |

### E. 层级组成性层：塔结构与层间规律（第五~六轮）

| # | 定律 | 形式化定理 | 陈述 | 依赖 |
|---|---|---|---|---|
| E1 | **个体遵循基本律** | `satisfiesQ_iff_weaving` | 编织恒等式（42-式）↔ 个体层的二次方程基本律——集合内的个体依旧满足基本规律 | D1 |
| E2 | **向上累积** | `closure_tower_accumulates` | 层级塔严格递增：8 < 64 < 420 < 840 | Foundation 既有定理 |
| E3 | **层级组成性** | `tower_determined_by_individuals` | 个体分量相同 ⇒ 集合层（e₁..e₄）、群阶层、全集层（closure_N）逐层全同——上层量是下层量的函数 | 无 |
| E4 | **层级分离（打包）** | `hierarchy_picture` | 三条合一：不可无限分解 ∧ 原子层固定（FTA）∧ 全集层值不被基本公理直接决定——"集合们的规律是另一层的规律" | A1+A3+B4 |
| E5 | **整除传递** | `nat_div_div_dvd`（及推论） | d₁ ∣ d₂ ∣ L → (L/d₁) ∣ (L/d₂) 且 d₁ ∣ (L/d₂)——闭包层级间整除结构的引理 | 无 |

### F. 桥接与值定理（同一定义的两种编码殊途同归；第二轮步骤 1）

| # | 桥接 | 定理 | 机制 |
|---|---|---|---|
| F1 | α⁻¹ 两编码恒同 | `WeaverPopulation.alpha_inv_exact_eq_inverseFineStructure` | `rfl`（定义性相等） |
| F2 | closure_exact = 420 | `WeaverPopulation.closure_exact_eq_totalClosure` | lcm 展开 + norm_num |
| F3 | period = 420 | `AlgebraicTimeCircle.ourUniverse_period_eq_totalClosure` | rw + rfl |
| F4 | Ω_Λ = 289/420 | `PhysicalConnect.omega_Lambda_eq_darkEnergyNum_ratio` | rw + simp |

---

## 三、非定律层（如实登记，不冒充定律）

### 【选择】定义选择清单（B 组定理给出独立性证据）

| 量 | 地位 | 独立性证据 |
|---|---|---|
| 素基底 P={2,3,5,7} | 定义选择 | 必要性已测（反模型 altBase=(2,3,5,9)：42 失效）；正向刻画见 D4/D5（"最小素数解"原理本身是【诠释】假设 6） |
| 群阶 12/60/168 | 定义选择 | B3（no_determiner） |
| lcm/2 规则 | 定义选择 | 必要性已测（/3 → 280 ≠ 420）；必要性 ≠ 正确性 |
| 8/64/840 | 定义选择 | level64_not_determined_by_fields（指数 6 无规范来源）；8 的 p₁³ 链接为注释级 |
| α⁻¹ 公式 137+9/250、bridge 250/9 | 定义选择 | B5（no_determiner）+ CODATA/Planck 经验数据只以定理前提出现（【诠释】假设 5） |
| 30/61（H₀ 口径） | 定义选择 | hubble_not_determined_by_fields |

### 【诠释】假设清单 1–7（详见 [DETERMINACY.md](DETERMINACY.md)）

1. 素基底 P 的物理身份；2. 群阶的物理身份；3. lcm/2 闭包规则的物理意义；
4. closure_sequence_extended 的层级诠释；5. CODATA/Planck 经验输入的地位；
6. **"宇宙取最小素数解"原理**（最小性本身已证，原理是诠释）；7. **ℕ 分解结构 ↔ 物理宇宙层级**的映射。

**未证未定义（不虚报）**："每层规律不同/影响递减"的定量意义、"基础规律最高级"——
本库只形式化了定性分离（组成性 E3 + 分离性 E4）。

---

## 四、公理审计证据（第七轮 AxiomAudit）

审计方式：[AxiomAudit.lean](CSQIT_W1/AxiomAudit.lean) 对上表全部 52 条定理
逐一执行 `#print axioms`，编译输出由 `lake env lean` 产生
（命令：`lake env lean CSQIT_W1/AxiomAudit.lean`，2026-11-05 实测）。

**审计结果（实测）**：52/52 条全部通过——

| 依赖公理集 | 条数 | 判读 |
|---|---|---|
| 零公理（does not depend on any axioms） | 10 | 纯构造性/可判定证明（如 decide、rfl 级） |
| `[propext]` | 10 | 仅命题外延性 |
| `[propext, Quot.sound]` | 3 | 命题外延性 + 商良构 |
| `[propext, Classical.choice, Quot.sound]` | 29 | 标准三公理全用（经典数学常态） |
| 含 `sorryAx` | **0** | **无任何占位符或未证断言** |

**判读**：`propext / Classical.choice / Quot.sound` 是 Lean/Mathlib 的标准三公理
（经典数学公共基础），其使用是数学实践的常态；`sorryAx` 是"未证明"的机器标记，
**全库核心定理零出现**——因此每条定律的证明项都经过了 Lean 内核的完整类型检查，
不存在占位符、循环论证或未证前提。GenerationBridge.lean:1427 的唯一真 sorry
（W2 条件性声明）**不在**上表任何定律的依赖链中（其模块未被任何审计对象 import）。

---

## 五、一句话总结

**在形式模型内，以下命题达到"无可辩驳"的最高标准**：
宇宙的分解结构不可无限延伸、终止于唯一刻画的素原子层（A 组）；
基本公理不决定上层结构的任何数值取值（B 组）；
给定基底/群阶后结构值被唯一强制（C 组）；
基底不是自由猜测而有全局最小素数解刻画（D 组）；
层级塔组成、累积且与基本公理分离（E 组）。
**哪些仍是自由选择、哪些仍是物理诠释，同样被如实登记**——
这份诚实正是本框架区别于伪科学的地方。
