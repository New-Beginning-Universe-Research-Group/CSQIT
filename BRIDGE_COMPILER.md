# BRIDGE_COMPILER · 两套公理的定位与并存说明

本文件说明 `CSQIT_Enhanced`（v11.2.8 全量移植）与 `CSQIT_W1`（v23 现有体系）的关系。
结论先行：**并存，不替代**。`CSQIT_W1` 一行未改。

## 1. 两套公理是什么

| 体系 | 位置 | 公理 | 覆盖 |
|---|---|---|---|
| 增强体系 | `CSQIT_Enhanced/Axioms.lean` | 21 个 `class`：A, A′, B, B′, B_totalOrder, B′_totalOrder, C, C′, D, D′, F, F′, G, G′, H, H′, I, I′, J, J′, K | 离散因果（B/B′）、量子振幅（C/C′）、编织（D/D′）、动力学（J/J′）、永恒此刻（K），四档组装结构 `Theory / Theory' / TheoryEternalNow / PartialTheory'` |
| v23 体系 | `CSQIT_W1/Foundation.lean` + `CSQIT_W1/CompilerAxioms.lean` | `AxiomA`(7)、`AxiomC`(4)、`AxiomG`(2)、`CompilerAxiom`(5) | 编译依赖代数 + 振幅 + 闭包/常数；**无因果序公理** |

## 2. 投影关系（已在 Lean 中证明）

`CSQIT_Enhanced.Bridge.compilerOfAxiomA` 表明：

```
CompilerAxiom (5 字段) = AxiomA (7 字段) 去掉 output 与 compose_output
```

- 投影是逐字段恒等的：`projection_fields_eq`（五组 `rfl`）。
- 反向不成立：`CompilerAxiom` 无法取回 `output`，也无法取回 `compose_output`。
- 因此两套体系不是竞争关系，而是**同一代数骨架的两个截面**：
  - v23 选择"只要编译依赖"，用 `core_collapse` 证明 `input ≡ []`；
  - 增强体系保留 `output`，并另加 `AxiomB` 的因果序与 `AxiomD` 的编织。

## 3. 为何并存

1. **v23 的 474 条定理与 `instNatAdd`/`instNatLeft`/`no_determiner` 一族依赖 `CompilerAxiom` 的 5 字段**；把它们换成 21 个类会破坏全部实例与独立性定理。故增强体系只能是上层模块。
2. **增强体系提供了 v23 没有的东西**：因果序 `le/lt`、局部有限性、编织 `op_weaving`、动力学 `evolve`、熵单调性。这些在 v23 中最多以定理名/注释出现（`AxiomDerivation.lean` 把 D/I/J 当定理推导），没有独立公理层。
3. **两套体系可以同时实例化在同一载体上**：`instNatAdd`（`CompilerAxiom ℕ ℕ`）与 `AxiomA ℕ ℕ` 的字段完全兼容；`AxiomA` 实例自动给出 `CompilerAxiom` 实例（`instCompilerOfAxiomA`）。

## 4. F1 的结论：`CompilerAxiom` 下无法表达因果序

这是可机器核对的字段事实：

- `CompilerAxiom` 的五个字段为
  `compose : C → C → C`、`assoc`、`input : C → List M`、`compose_input`、`input_nodup`。
- 其中 `M` **只出现在 `input : C → List M`**，且该字段类型是"规则到关系元列表"的映射。
- `CompilerAxiom` 中**没有任何字段的类型是 `M → M → Prop`**，也没有任何字段把两个关系元联系起来。
- 因此 `le / lt` 不可能由 `CompilerAxiom` 的字段定义或约束；它只能作为**外部结构**附加。
  `AxiomB`、`AxiomB'`、`AxiomB_totalOrder` 正是这样的附加层。

这与 v23 `BOUNDARIES.md`/F1 的结论一致：`CompilerAxiom` 不约束任何 M 上的结构，故"因果""时序""局部有限"全部在公理层之外。

## 5. 定理覆盖范围（谁管什么）

| 问题 | 归属 |
|---|---|
| 规则的组合、依赖传递、`input ≡ []` | `CompilerAxiom` / `AxiomA`（两者都能证） |
| 因果偏序、严格序、局部有限 | 仅 `AxiomB` / `AxiomB'` |
| 编织 `op_weaving`（因果裂缝不存在） | 仅 `AxiomD` / `AxiomD'` |
| 复振幅、幺正性、振幅单射 | `AxiomC` / `AxiomC'`（v23 也有 4 字段的 `AxiomC`） |
| 演化 `evolve` 与时间箭头 | 仅 `AxiomJ` / `AxiomJ'` |
| 因果熵与信息单调性 | 仅 `AxiomI` / `AxiomI'` |
| 永恒此刻 / 全息 | 仅 `AxiomK`（研究提案级） |

## 6. 语义空洞的机器化结论（Bridge.lean）

- `base_input_empty`：`AxiomA` 本身迫使 `input ≡ []`（只依赖 `compose`、`compose_input`、`input_nodup`）。
- `base_weaving_vacuous`：`AxiomB.weaving_axiom` 的前提对任意对象对都不成立。
- `enhanced_input_empty` / `enhanced_weaving_vacuous`：`AxiomA'` 同样迫使 `input ≡ []`，故 `AxiomB'.weaving_axiom'` 也恒假。
- `fin7_opweaving_nonvacuous`：增强版**唯一**真正非空洞处是 `AxiomD'.op_weaving`——Fin 7 模型中 α=0、β=1、γ=1 是逐项可验算的见证。

**结论**："增强版修复了空洞"只对 `op_weaving`（output 层）成立，不对 `weaving_axiom'`（input 层）成立。原因是 `compose_input + input_nodup` 在任何变体下都与非空输入不相容，`combine` 的引入不改变这一点。
