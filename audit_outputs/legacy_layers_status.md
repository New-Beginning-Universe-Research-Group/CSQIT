# 遗留层机检状态（2026-12-24）

本文件记录把 `Core/`、`Unified/`、`DerivedLaws/` 三批"构建外"代码纳入机检的结果。目的只有一个：**把边界钉成可核文件**，不是把这些声明升格为 W1 成果。

## 一、结论速览

| 层 | 模块数 | 库名 | 是否在 `default_target` | 机检结果 |
|---|---|---|---|---|
| `Core/`（W1·W2·W3） | 52 | `CSQIT_CoreLegacy` | 否（显式构建） | ✅ 3332 jobs，0 error |
| `Unified/` | 11 | `CSQIT_UnifiedLegacy` | 否（显式构建） | ✅ 0 error |
| `DerivedLaws/` | 25 | `CSQIT_DerivedLaws` | 否（显式构建） | ❌ 0/25，293 条 error（2026-12-24 重写前的状态；重写后 2034 jobs、零 error） |

三者合计 88 个 `.lean` 文件。静态清点：`theorem`+`lemma` = **711**（与既有静态审计的 711 精确一致），含 `def`/`instance`/`structure`/`abbrev` 共 1234 条声明。

## 二、红名单（`Core/` 层，六条 + 一类）

| 项 | 位置 | 性质 |
|---|---|---|
| `seventh_root_sum_neg_one` | `Core/W2/B_V_Naturalness.lean:406` | 自定义 axiom |
| `cos2pi7_cubic_equation` | `Core/W2/B_V_Naturalness.lean:415` | 自定义 axiom |
| `past_closed := sorry` | `Core/W2/Models/FiniteWeavingExamples.lean:183` | 有意保留的反例占位 |
| `rep_in_carrier := sorry` | 同上 `:185` | 同上 |
| `combine_closed := sorry` | 同上 `:186` | 同上 |
| `internally_connected := sorry` | 同上 `:187` | 同上 |

另有一类**空签名占位**（`sorry` 审计查不到，需按同一口径标注）：

| 项 | 位置 | 说明 |
|---|---|---|
| `timelike_defect_telescoping` | `Core/W2/ContinuumLimit.lean:1183-1193` | 注释自述"证明暂时使用 sorry，待后续版本修复"，实际写法是把类型降格为 `True`、证明写 `trivial`。语法上零 sorry，语义上仍是占位 |

`Core/` 内其余 40 余处 `sorry` 字样全部出现在注释或"无 sorry / 无 admit"的自述句里，逐条核对过，不构成实际占位。

## 三、`DerivedLaws/` 失败归类（293 条 error）

| 条数 | 错误 |
|---|---|
| 48 | 注释/文档字符串定界错（报 unexpected token 于文档注释起始处，expected lemma） |
| 47 | 实例合成失败（failed to synthesize instance） |
| 30 | 类型不匹配（Application type mismatch） |
| 28 | Function expected at |
| 16 | 同上定界错（expected lemma），出现在 `end` 处 |
| 12 | 已删常数 `Complex.abs` |
| 8 + 8 | 类型不匹配 / unsolved goals |
| 7 | expected token |
| 6 | `simp` made no progress |
| 4 | 已删常数 `CSQIT.AxiomA.id` |
| 3 + 3 | 非法 binder 标注 / 未知命名空间 `Weave` |
| 2 + 2 + 2 + 2 + 1 + 1 + 1 | `Complex.sqrt_normSq`、`par_comm`、`par_left_empty`、`par_right_empty`、`interchange`、`par_assoc`、`TwoAspectTheorems`、`Real.pow_le_pow_of_le_left` 等未知标识符/常数 |
| 2 + 1 | 需要 `noncomputable`（`deriv`、`Real.log`） |
| 若干 | `rfl` 失败、缺分支、strict positivity 等 |

性质判定：这是 **Mathlib pin 迭代后的真实 API 腐烂 + 一次性批量改写留下的注释定界缺陷**，不是构建配置问题。修复涉及改动 25 个历史文件，须单独立项，本轮不做。

## 四、复现命令

```bash
# 环境（WSL，避开 /usr/local/bin/lean 4.29.1）
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.29.0-rc6/bin:/usr/bin:$PATH"
cd /mnt/d/CSQIT-v23-fix

# 1. Core 层（52 模块，约 3 小时）
lake build CSQIT_CoreLegacy

# 2. Unified 层（11 模块）
lake build CSQIT_UnifiedLegacy

# 3. DerivedLaws（预期失败，用于复现错误清单）
lake build CSQIT_DerivedLaws

# 4. 静态红名单
grep -rnE "^[[:space:]]*axiom[[:space:]]" Core Unified DerivedLaws --include='*.lean'
grep -rn "\bsorry\b" Core/W2/Models/FiniteWeavingExamples.lean
```

## 五、口径变更（重要）

自 2026-12-24 起，`default_target` 由九库扩为十一库（新增 `CSQIT_CoreLegacy`、`CSQIT_UnifiedLegacy`）。因此：

- 「**零 sorry、零自定义公理**」只对**原九库**成立；
- 对含遗留层的**新默认目标**不成立——上表六条红名单 + 一类空签名占位即反例；
- 325 条被审计 W1 定理的口径**不变**（232 V1Bridge + 40 LayerTower + 16 LayerCuts + 37 Enhanced），遗留层不计入其中。

任何对外表述若仍写「全量构建 0 sorry」，须同时给出上述限定，否则属口径错误。
