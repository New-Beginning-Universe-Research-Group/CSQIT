# 474 条 theorem/lemma 层级标注审计（定稿）

- 仓库：`D:\CSQIT-v23-fix`（WSL 侧 `/mnt/d/CSQIT-v23-fix`）
- 基线：`b1e1e25`（判定标准 `TIER_CRITERIA.md` + 初版待补清单）
- 当前：`42f0576`（22 个逐文件补标提交 + 1 个档位冲突修正提交之后）
- 判定口径：`TIER_CRITERIA.md`（W1 严格 / W2 条件性 / W3 层诠释；混合取最弱档并注明）
- 机器复核脚本：`.lake/audit_tiers.py`（未入库；算法见 §4，可手工复现）

## 结论摘要

| 指标 | 数值 | 复核依据 |
|---|---|---|
| theorem/lemma 声明总数 | **474** | 29 个命题模块（另 4 个增强模块不计） |
| 带紧邻层级标签 | **474 / 474（100%）** | `audit_tiers.py CSQIT_W1` → `MISSING=0` |
| 补标阶段新增标签注释 | **291 行** | `git diff b1e1e25..9d627d7`（22 文件、+295/−0） |
| 其中首次获得标签的声明 | **274 条** | 基线重算：200 已标注 / 274 未标注 |
| 其中重复标注（原已有档位文字） | **17 条** | 16 条初版清单误列 + `Main.csqit_w1_final_synthesis` 1 条 |
| 新增标签档位分布 | **W1 209 / W2 43 / W3 39** | 逐文件表求和 = 291 |
| 全库最终档位分布 | **W1 379 / W2 55 / W3 40** | `audit_tiers.py CSQIT_W1` |
| 改动规模 | 补标 **22 文件 +295/−0**；修正 **1 文件 +3/−3** | `git diff --ignore-cr-at-eol --numstat b1e1e25..9d627d7` + `git show --numstat 42f0576` |

`+295` 行全部为注释/文档字符串行：其中 291 行为新增层级标签注释，4 行为 `QuantumCorrection.lean` 文档字符串正文续行。未改任何定理陈述、证明体、`import` 或 `lakefile.lean`。

## 1. 逐文件分布（22 个有补标的文件）

「新增行」严格等于 `git diff --numstat` 的插入行数；「新增标签」为其中标签注释条数（`QuantumCorrection` 的 4 行续行不计入标签）。「重复」指该声明在基线时已带档位文字（位于多行文档字符串内，初版工具遇空行截断未识别）。

| 文件 | commit | 新增行 | 新增标签 | W1/W2/W3 | 其中重复 | 声明数 | 基线未标注 |
|---|---|---|---|---|---|---|---|
| `CSQIT_W1/IndependenceCheck.lean` | `f1a9e0f` | 83 | 83 | 55/26/2 | 0 | 85 | 83 |
| `CSQIT_W1/SequenceStructure.lean` | `fa21c26` | 43 | 43 | 39/2/2 | 0 | 43 | 43 |
| `CSQIT_W1/PhysicalPredictions.lean` | `4674695` | 31 | 31 | 13/2/16 | 0 | 33 | 31 |
| `CSQIT_W1/TwoAdicStructure.lean` | `20522a1` | 25 | 25 | 24/0/1 | 0 | 25 | 25 |
| `CSQIT_W1/MinimalCost.lean` | `e19a203` | 20 | 20 | 10/0/10 | 0 | 20 | 20 |
| `CSQIT_W1/CrossConsistency.lean` | `19a8d8c` | 17 | 17 | 16/0/1 | 0 | 17 | 17 |
| `CSQIT_W1/WeaverPopulation.lean` | `dfd814c` | 11 | 11 | 8/3/0 | 0 | 11 | 11 |
| `CSQIT_W1/ObserverLayering.lean` | `be733b5` | 10 | 10 | 6/1/3 | 6 | 14 | 4 |
| `CSQIT_W1/PhysicalConnect.lean` | `3ca6549` | 8 | 8 | 5/0/3 | 0 | 8 | 8 |
| `CSQIT_W1/CompilerAxioms.lean` | `4c8d1a5` | 6 | 6 | 6/0/0 | 0 | 6 | 6 |
| `CSQIT_W1/QuantumCorrection.lean` | `eabcac7` | 10 | 6 | 5/1/0 | 2 | 9 | 4 |
| `CSQIT_W1/AttractorPrototype.lean` | `0593b84` | 5 | 5 | 0/5/0 | 0 | 5 | 5 |
| `CSQIT_W1/CurvatureEnergyRefutation.lean` | `742d4fb` | 5 | 5 | 5/0/0 | 0 | 5 | 5 |
| `CSQIT_W1/GenerationBridge.lean` | `39db116` | 4 | 4 | 4/0/0 | 0 | 4 | 4 |
| `CSQIT_W1/TwoAspectNoFinite.lean` | `433f699` | 4 | 4 | 1/3/0 | 0 | 4 | 4 |
| `CSQIT_W1/Foundation.lean` | `e0a979a` | 3 | 3 | 3/0/0 | 2 | 75 | 1 |
| `CSQIT_W1/GroupTheoreticOrigin.lean` | `f5f1163` | 3 | 3 | 3/0/0 | 3 | 41 | 0 |
| `CSQIT_W1/Main.lean` | `72942f9` | 2 | 2 | 2/0/0 | 1 | 2 | 1 |
| `CSQIT_W1/CoreCollapse.lean` | `52d824a` | 2 | 2 | 2/0/0 | 2 | 8 | 0 |
| `CSQIT_W1/AxiomIndependence.lean` | `bcdad04` | 1 | 1 | 1/0/0 | 0 | 1 | 1 |
| `CSQIT_W1/AlgebraicTimeCircle.lean` | `d6b0265` | 1 | 1 | 0/0/1 | 0 | 14 | 1 |
| `CSQIT_W1/TwoAspect.lean` | `12f6c04` | 1 | 1 | 1/0/0 | 0 | 6 | 0 |
| **合计（22 文件）** | — | **295** | **291** | **209/43/39** | **17** | **436** | **274** |

其余 7 个模块（`AxiomDerivation` 5、`AxionDarkEnergy` 4、`CSQITWeaver` 2、`Declaration` 13、`GravitationalAnomaly` 6、`QuantumTimeCircle` 4、`TopologicalTime` 4）共 38 条声明在基线时已全部带标，本轮无改动。436 + 38 = **474**。

## 2. 初版清单偏差说明（187/287 → 200/274）

`b1e1e25` 提交的初版清单写「已标注 187 / 未标注 287」。用定稿口径对同一基线树（`git archive b1e1e25`）重算，结果为「**已标注 200 / 未标注 274**」。差额 13 = 16 − 3：

1. **16 条被初版工具误列为未标注**。这些声明的档位文字写在同一段多行文档字符串内，但工具按「声明前 ≤12 行、遇空行即止」扫描，被文档字符串中的空行截断：
   - `CoreCollapse.input_must_be_empty`、`CoreCollapse.no_causal_input`
   - `Foundation.speedOfLight_ratio`、`Foundation.speedOfLight_QCD_ratio`
   - `GroupTheoreticOrigin.three_triangle_types_distinct`、`three_minimal_quotient_orders`、`three_triangle_quotients_give_baseP`
   - `ObserverLayering.cos_at_alpha_level`、`sin_at_alpha_level`、`weaver_radial_at_alpha_level`、`cp_phase_at_alpha_level`、`observed_equals_bare_at_alpha_level`、`alpha_fraction_is_inv_observerBridge`
   - `QuantumCorrection.e1_sq_sub_e3_eq_p1p2p4`、`obs_molecular_sum_eq_N`
   - `TwoAspect.standard_theory_two_aspect_dichotomy`
2. **4 条未列入初版清单**：
   - `IndependenceCheck.satisfiesQ_iff_weaving`（确实无标签）
   - `PhysicalConnect.csqit_w1_unified_summary`（确实无标签）
   - `Main.csqit_w1_no_external_constants`（确实无标签）
   - `Main.csqit_w1_final_synthesis`（原 docstring 标题已含「W1 严格」，补标为重复）
   其中 `Main.lean` **整文件**在初版清单中无任何条目（缺陷 b）。
3. 因此 `187 + 16 − 3 = 200`，`287 − 16 + 3 = 274`。本轮新增 291 行标签 = 274 条首次标注 + 17 条重复（16 条误列 + `Main.csqit_w1_final_synthesis`）。

工具缺陷归纳：
- **缺陷 a（空行截断）**：扫描窗口不跨越文档字符串块，把多行 docstring 内已有档位文字判为无标签。
- **缺陷 b（文件漏扫）**：`Main.lean` 未进入清单生成，2 条声明均未列出。
- **缺陷 c（提交说明与内容不符）**：`f1a9e0f` 的提交说明写「82 条」，该提交实际插入 83 行（第 83 条 `satisfiesQ_iff_weaving` 已在同一提交内）。数字以 `git diff` 为准。

## 2.1 重复标注核查（17 条）

对 17 条重复标注逐条比对「基线 `b1e1e25` 已有档位文字」与「新增标签行」的主档（取 `W[123]` 首次出现者，行号为各版本文件内的实际行号）。结论：**14 条同档（冗余但不冲突）、3 条不同档（已按方案 A 修正）**。

### 同档（14 条）

| 文件 | 声明 | 基线档位（行） | 新增档位（行） |
|---|---|---|---|
| `CoreCollapse` | `input_must_be_empty` | W1（L51） | W1（L56） |
| `CoreCollapse` | `no_causal_input` | W1（L76） | W1（L82） |
| `Foundation` | `speedOfLight_ratio` | W1（L363） | W1（L368） |
| `Foundation` | `speedOfLight_QCD_ratio` | W1（L386） | W1（L392） |
| `GroupTheoreticOrigin` | `three_triangle_types_distinct` | W1（L176） | W1（L186） |
| `GroupTheoreticOrigin` | `three_minimal_quotient_orders` | W1（L194） | W1（L201） |
| `GroupTheoreticOrigin` | `three_triangle_quotients_give_baseP` | W1（L211） | W1（L222） |
| `Main` | `csqit_w1_final_synthesis` | W1（L31） | W1（L39） |
| `ObserverLayering` | `cos_at_alpha_level` | W1（L92） | W1（L98） |
| `ObserverLayering` | `sin_at_alpha_level` | W1（L100） | W1（L107） |
| `ObserverLayering` | `alpha_fraction_is_inv_observerBridge` | W1（L163） | W1（L174） |
| `QuantumCorrection` | `e1_sq_sub_e3_eq_p1p2p4` | W1（L53） | W1（L57） |
| `QuantumCorrection` | `obs_molecular_sum_eq_N` | W2（L180） | W2（L192） |
| `TwoAspect` | `standard_theory_two_aspect_dichotomy` | W1（L171） | W1（L178） |

这 14 条属同一档位的重复登记，不改变任何判档结论。此前保留以维持「每条声明均有紧邻标签」的可审计形态；2026-11-08 已按「保留信息更完整的一条」原则清理（见下文「同档冗余清理」）。

### 同档冗余清理（2026-11-08）

处理原则：每对只留一条。保留各声明的 `-- 层级：…` 判定行（它含判档依据，信息更完整），删除 docstring 标题内重复的短档位短语（如「（W1 严格）」）；不合并语义、不改动档位判定、不动定理陈述与证明体。`Main.csqit_w1_final_synthesis` 的保留行原含自指短语「沿用本文件 docstring 口径；」，随 docstring 短语一并删除，避免悬空引用。改动规模 7 文件 +15/−15（14 条短语删除 + 该自指短语删除）。

| 文件 | 声明 | 保留（`-- 层级` 行） | 删除（docstring 短语） |
|---|---|---|---|
| `CoreCollapse` | `input_must_be_empty` | W1，含 AxiomA 下自组合矛盾的判据 | 「W1 严格，」 |
| `CoreCollapse` | `no_causal_input` | W1，含「由 input_must_be_empty 推出」判据 | 「，W1 严格」 |
| `Foundation` | `speedOfLight_ratio` | W1，含 field_simp/ring 判据 | 「（W1 严格）」 |
| `Foundation` | `speedOfLight_QCD_ratio` | W1，含代入与 norm_num 判据 | 「（W1 严格）」 |
| `GroupTheoreticOrigin` | `three_triangle_types_distinct` | W1，含三条不等式合成判据 | 「**W1 严格**：」 |
| `GroupTheoreticOrigin` | `three_minimal_quotient_orders` | W1，含 decide 判据 | 「**W1 严格**：」 |
| `GroupTheoreticOrigin` | `three_triangle_quotients_give_baseP` | W1，含 Finset 并集 decide 判据 | 「**W1 严格**：」 |
| `Main` | `csqit_w1_final_synthesis` | W1，含合取来源判据 | 「（W1 严格，零 sorry）」；保留行删自指短语 |
| `ObserverLayering` | `cos_at_alpha_level` | W1，含三角函数判据 | 「（W1 严格）」 |
| `ObserverLayering` | `sin_at_alpha_level` | W1，含三角函数判据 | 「（W1 严格）」 |
| `ObserverLayering` | `alpha_fraction_is_inv_observerBridge` | W1，含倒数恒等式判据 | 「（W1 严格定理）」 |
| `QuantumCorrection` | `e1_sq_sub_e3_eq_p1p2p4` | W1，含对称多项式求值判据 | 「（W1 严格定理）」 |
| `QuantumCorrection` | `obs_molecular_sum_eq_N` | W2，含外部观测输入判据 | 「**W2 条件性定理**：」 |
| `TwoAspect` | `standard_theory_two_aspect_dichotomy` | W1，含环境参数判据 | 「（W1 严格）」 |

清理后复核：

- `audit_tiers.py CSQIT_W1`：`TOTAL_DECL=474 LABELED=474 MISSING=0 W1=379 W2=55 W3=40`（与清理前逐项一致）。
- 逐条复查：14 条声明的「声明行向上至空行」窗口内档位提及恰为 1 处，即保留的 `-- 层级` 行；无声明因删除而失去标签。
- 全量 `lake build` 通过（单进程，无并发），零新增 axiom、零 sorry。

### 不同档（3 条，已按方案 A 修正）

三条冲突全部位于 `CSQIT_W1/ObserverLayering.lean`：基线 docstring 写「W1 严格」，而本轮新增标签按 `TIER_CRITERIA.md` 操作细则第 3 条（把 `def` 的算术值叙述为物理量/观测值，含「观测对应」类断言）判为 W3，属同一紧邻注释区内并存两个不同主档。

| 声明 | 基线 docstring（行） | 新增标签（行） | 判定 | 改后状态 |
|---|---|---|---|---|
| `weaver_radial_at_alpha_level` | W1（L108） | W3（L113 docstring / L117 `-- 层级` 行） | W3 正确、原 W1 过强 | **已修正**：docstring 改为「W3 层诠释；另含 W1 代数部分」（`42f0576`） |
| `cp_phase_at_alpha_level` | W1（L118） | W3（L124 / L128） | 同上 | **已修正**：同上（`42f0576`） |
| `observed_equals_bare_at_alpha_level` | W1（L139） | W3（L146 / L150） | 同上 | **已修正**：同上（`42f0576`） |

修正方式（方案 A，`42f0576`，单文件 +3/−3）：仅把三行原 docstring 的档位短语「（W1 严格）/（W1 严格定理）」替换为「（W3 层诠释；另含 W1 代数部分）」，句子其余内容、`-- 层级：…` 新增行、定理陈述与证明体均逐字未动。改后同文件复算：14 条声明中不存在「docstring 主档 ≠ 新增标签主档」的情形（0 conflict）。

### 附：`QuantumCorrection.lean` 4 行续行不属重复标注

该文件 10 行新增中，6 行为标签行、4 行为 4 条原无 docstring 定理所补两行文档字符串的**第二行（说明句）**，对应 `Omega_Lambda_obs_mkBase_eq_267_over_420`、`Omega_b_obs_mol_eq_21`、`Omega_b_obs_mkBase_eq_21_over_420`、`Omega_DM_obs_mkBase_eq_132_over_420`，不构成与基线标签并存的两个档位。

## 3. 判定算法（定稿口径）

对每个 `theorem` / `lemma` 声明行（排除 `def` / `structure` / `instance`）：

1. 从声明行向上逐行扫描；
2. 遇到空行即停止（`-/` 例外：回跳到该文档字符串起始 `/--`，把整块一并检查）；
3. 窗口内出现 `W1`、`W2` 或 `W3` 即计为该声明带层级标签；
4. 全库统计：`TOTAL_DECL=474`、`MISSING=0`。

脚本用同一函数在基线树与当前树上各跑一次，差异即「本轮首次获得标签的声明」。

## 4. 复现命令

```bash
cd /mnt/d/CSQIT-v23-fix
export GIT_CEILING_DIRECTORIES=/mnt/d

# 补标阶段改动规模（须为 22 files / 295 insertions / 0 deletions）
git diff --ignore-cr-at-eol --numstat b1e1e25..9d627d7

# 档位冲突修正阶段（须为 1 file / 3 insertions / 3 deletions）
git show --numstat --format= 42f0576

# 基线树
rm -rf /tmp/base && mkdir -p /tmp/base
git archive b1e1e25 CSQIT_W1 | tar -x -C /tmp/base

# 现状与基线（前者 MISSING=0；后者 W1 186/W2 13/W3 1，合计 200）
python3 .lake/audit_tiers.py CSQIT_W1
python3 .lake/audit_tiers.py /tmp/base/CSQIT_W1
```

## 5. 备注

- 层级标签为 Lean 注释，不改变任何声明或证明：补标阶段 22 文件为 **+295/−0**；随后的档位冲突修正（`42f0576`）为单文件 **+3/−3**，仅替换 3 行文档字符串的档位短语，定理陈述与证明体逐字未动。
- 295 行中 4 行为 `QuantumCorrection.lean` 文档字符串正文（补标时补全的说明句），其余 291 行为标签行。
- 全库最终分布（W1 379 / W2 55 / W3 40）与补标阶段新增行分布（W1 209 / W2 43 / W3 39）不是同一口径：前者含基线已有的 200 条，后者只计本轮新增的 291 行。修正`42f0576` 不改变任何声明的有效主档（三处原 docstring 已与新增标签一致，本就更接近 W3），故 474 条统计不变。
- 编译与 `#print axioms` 依赖集不变性不属于本文件范围；相关验收记录见上一轮构建日志。
