# 分层 AxiomC 塔 · 设计候选（CSQIT_LayerTower）

> 工作区：`D:\CSQIT-v23-fix`。日期：2026-11-09。
> 对象：第三轮讨论中提出的“分层 AxiomC 塔（`L₀ → L₁ → … → L_∞` + 余极限）”。
> 产出：独立目录 `CSQIT_LayerTower/`（`Tower.lean`、`Top.lean`、`AxiomCMaximality.lean`、`Potential.lean`）+ 本文档。
> 纪律：零新增 `axiom`、零 `sorry`；不改动既有 474 条声明的陈述与证明；
> 不触碰 `CSQIT_W1` / `CSQIT_Enhanced` / `CSQIT_V1Bridge` 任何文件。
> 构建：四个模块均以 `lake env lean` 单文件机检通过（0 error / 0 warning）；
> 全程未与另一会话并发全量 `lake build`（见 §8）。

---

## 0. 一句话结论

**塔的形状可以落地，塔的叙事大部分不能。**

- 可以落地且已机检：**层是环境模型的闭子模型**、**层间是嵌入**、**塔顶是 `Set` 级并（余极限）**、`AxiomA`/`AxiomC` 由限制免费继承（B 档）。
- 不能落地：**“每层携带不同依赖/规则”**——`core_collapse` 强制每一层 `input ≡ []`（A 档，直接撞上）。
- 不能落地：**“每层新增公理”**——塔里的每一层都是同一个环境模型的限制，字段全部继承；塔只能分层**载体与振幅值**，不能分层**公理**。
- 不能当成前提：**“全集/塔顶自动存在且自动最大”**——G44 否定典范最大序。第二轮已把 G44 升级到 `AxiomC` 世界：存在满足 `AxiomA+AxiomC` 的塔，其塔顶**没有最大相容序**（`pairTower_top_no_maximal_order`）；但这是**条件定理 + 反例**，不是“所有塔顶都无最大序”。
- 必须新立公设：**“引力”**——`AxiomA` 七字段与 `AxiomC` 四字段都没有势/度规/曲率字段（全库零命中），只能是 C 档接口。接口已参数化到任意载体（`AdditivePotential M C`）；且**零势恒存在**，真正的内容是“存在非零势”，其数值不被任何字段决定。

---

## 1. 塔的形状（定死）

### 1.1 索引与层

```
L₀ ⊆ L₁ ⊆ L₂ ⊆ … ⊆ L_∞,        L_∞ := ⋃ᵢ Lᵢ
```

- 索引类型只要求 `LinearOrder`，**不要求有最大元**（`RuleTower`，`Tower.lean`）。
  这样 `L_∞` 不是任何一个有限层，也不需要 `WithTop`。
- 每层是环境载体 `C` 的**非空、对 `compose` 封闭的子集**（`carrier` / `closed_compose` / `nonempty_layer`）。
- 层与层之间是**嵌入** `Lᵢ ↪ L_∞`（`layerToTop`，`layerToTop_injective`，`layerToTop_compose`）。

### 1.2 为什么是嵌入，不是投影

| 方案 | 需要什么 | 为什么否掉 |
|---|---|---|
| 投影（`L_{i+1} ↠ Lᵢ`） | 统一的保结构满射/截面 | G1 `no_uniform_compatible_order` 封死“从五字段统一抽取序”；G23 `no_surjective_self_pi` 封死“自载体到自身函数空间的满射”。两者都要求“统一导出 + 满”，正是投影方向需要的 |
| 投影 + 商 | 商上重新证明振幅单射 | `amplitude_injective` 在商上一般失效（不同元素可坍缩到同一振幅），塔顶就不再是 `AxiomC` 模型 |
| 嵌入 | 只需单射 + 结构保持 | 现成：子类型的值映射；`compose` 由层闭包保证不出层（`top_closed` 用 `max i j` 合并两层） |

结论：**嵌入**。这也符合“规则向上聚合”的方向。

### 1.3 余极限在哪个范畴取

| 范畴 | 判定 | 理由 |
|---|---|---|
| `Set` | **采用（载体层）** | 模型载体本来就是类型；`⋃ᵢ Lᵢ` 是 `Set` 中的并，其“最小上界”性质已机检：`top_is_colimit : top T ⊆ S ↔ ∀ i, Lᵢ ⊆ S` |
| `Type` | **采用（模型层）** | 在 `Set` 并之上重建 `AxiomA`/`AxiomC` 实例（`topAxiomA` / `topAxiomC`），`top_model_exists` 机检 |
| `Simple`（多排序/简单类型） | 不采用 | v23 只有一个载体类型 `C` 与一个态射类型 `M`；多排序需要新定义（B 档起步），且与“单载体嵌入”叙事冲突 |
| `NonSym`（非对称 operad） | 不采用 | v23 全库无 operad 结构（仅 `CSQIT_Enhanced/Axioms.lean` 一处注释提到 operad）；G22/G25 已表明“把 operad 结构忠实塞进单载体”不可行 |

**定死写法**：载体层取 `Set` 并（最小上界），模型层在 `Type` 中重建；不引入 operad/多排序范畴。任何声称“operad 层面的塔余极限”的说法，在 v23 里都缺对象（C 档）。

---

## 2. 每层携带什么（字段表）

> 归属先纠正：`compose` / `compose_assoc` / `input` / `input_nodup` / `compose_input` / `output` / `compose_output` 属 **AxiomA**；
> `amplitude` / `norm_one` / `comp_rule` / `amplitude_injective` 属 **AxiomC**。`compose`/`assoc` **不是** AxiomC 字段。

| 字段 | 归属 | 层间行为 | 档 | 依据 |
|---|---|---|---|---|
| `compose` | AxiomA | **保留**：逐层闭包；顶层用 `max i j` 合并两层 | B | `layerAxiomA`、`topAxiomA`、`top_closed` |
| `compose_assoc` | AxiomA | **保留**：子类型 `Subtype.ext` 归约到环境结合律 | B | `layerAxiomA`、`topAxiomA` |
| `input` | AxiomA | **被压平**：每层与顶层恒 `[]` | **A** | `layer_input_empty`、`top_input_empty`（`CoreCollapse.input_must_be_empty`） |
| `input_nodup` | AxiomA | 保留（空表上恒真） | A | 同上 |
| `compose_input` | AxiomA | 保留（`[] ++ [] = []`） | A | `layerAxiomA`、`topAxiomA` |
| `output` | AxiomA | **保留**（取环境模型的值） | B | `layerAxiomA`、`topAxiomA` |
| `compose_output` | AxiomA | 保留（环境等式直接下放） | B | 同上 |
| `amplitude` | AxiomC | **保留（限制）**：层/顶振幅 = 环境振幅∘`Subtype.val` | B | `layerAxiomC`、`topAxiomC` |
| `norm_one` | AxiomC | **保留；可放宽**为 `amplitude_ne_zero`（`WeakAxiomC`），compose 刚性无损失 | A（引用 G41） | `CSQIT_V1Bridge.WeakAxiomC`、`axiomC_implies_weakAxiomC` |
| `comp_rule` | AxiomC | **保留** | B | `layerAxiomC`、`topAxiomC` |
| `amplitude_injective` | AxiomC | **保留（限制保持单射）；不可放宽** | A（引用 G41）+ B | `amplitude_injective` 实例；G41 表明刚性来自 `comp_rule + 单射 + 非零` |

### 2.1 哪些被“替换”

**建议（未形式化，D 档禁止当作定理）**：在塔语境中把 `input` 字段**替换为常量 `[]` 的接口**。理由：`core_collapse` 已把它压成死字段；保留它只会诱导“依赖可分层”的错误叙事。

### 2.2 关键限制：塔只能分层载体与振幅值，不能分层公理

所有层都是**同一个环境模型**的限制。因此：

- 层 i 与层 j 的 `compose`/`assoc`/`comp_rule`/`injective` 是**同一批**，不是“逐层更强的规则”。
- 想让某层使用更弱的公理（例如只满足 `WeakAxiomC`）只是**观察方式**：顶层仍继承环境的完整 `AxiomC`。
- 想让某层使用**不同**的 `compose`，就必须放弃“嵌入保持结构”，退化为 `Type` 层的裸映射；此时塔顶的 `AxiomA` 无法重建，只能**新立公设**（C 档）。

这就是“每层有规则”的精确边界：**有层，有闭包，但没有“逐层新增规则”**。

---

## 3. 与已证结论的相容性（逐条）

| # | 已证结论 | 塔中的表现 | 判定 | 证据 |
|---|---|---|---|---|
| 1 | `no_uniform_compatible_order`（G1） | 塔本身**不产生序**；但塔住在 `AxiomC` 世界，层只要满足 `1 ∉ range(amplitude)` 就有序（G39b）。这是**条件**，不是新公设 | 已被覆盖（条件化） | `layer_has_order_iff`、`top_has_order_iff`、`layer_no_one_mono`、`top_no_order_of_amp_one` |
| 2 | `no_uniform_fixed_point_five`（G2） | 见证塔顶（`a∘b=a+b+1`）**无不动点**；`addModel` 塔顶有 0。塔不放宽这个模型依赖性 | 已被覆盖（并加强） | `witnessTower_top_no_fixed_point` |
| 3 | `core_collapse`（`input ≡ []`） | 每一层、塔顶全为 `[]`。**“分层依赖”叙事被直接否定** | 已被覆盖（加强到逐层） | `layer_input_empty`、`top_input_empty` |
| 4 | `no_surjective_self_pi`（G23） | 塔顶非平凡时，不存在自生成满射 `Φ : Top → (Top → Top)` | 已被覆盖（顶层推论） | `witnessTower_top_no_self_generation` |
| 5 | G44：`no_maximal_compatible_order`（典范最大序不存在） | 已在 `AxiomC` 环境构造出反向边实例：乘积模型（`pairAxiomC`）上两条相容序方向相反 ⇒ 无共同上界；同一模型上的 `univTower` 塔顶同样无最大序 | **已覆盖（A 档条件定理 + 反例）** | `no_maximal_of_opposite_compatible_edges`、`pairAxiomC_two_orders_opposite`、`exists_axiomC_model_no_maximal_order`、`pairTower_top_no_maximal_order` |

### 3.1 关于 G44 的补证（第二轮已闭合）

G44 原本只在**纯 `AxiomA`** 的乘积模型上证明“两条方向相反的可容许边 ⇒ 无最大相容序”。第二轮补上了 `AxiomC` 环境：

- 乘积模型的 `AxiomC` 实例 `pairAxiomC` 早已存在（四字段齐备：`norm_one` / `comp_rule` / `amplitude_injective`）；
- 因此 `pairAxiomC_two_orders_opposite` 在**同一个 `AxiomA+AxiomC` 模型**上给出两条方向相反的 `Compatible` 关系，且无共同上界；
- `pairTower_top_no_maximal_order` 把该反例搬到 **`univTower` 的塔顶**（塔顶 = 全体）。

仍然**不**成立的是无条件版本：

- “所有 `AxiomC` 塔顶都没有最大序”是**假**的（全序塔有唯一序，从而有最大序）；
- 正确的条件定理写法：若塔顶存在一对点上方向相反的相容边，则塔顶无最大相容序；这条条件必须逐塔检查（`no_maximal_of_opposite_compatible_edges`）。

### 3.2 关于“每层需要因果序时靠什么绕开 G1”

精确答案：**靠该层的振幅值域避开 1**，不是靠新公设，也不是靠塔结构。

- 层 i：`(∃ 相容严格偏序) ⟺ ∀x∈Lᵢ, amp(x) ≠ 1`（`layer_has_order_iff`）。
- 因为环境振幅是单射的，全环境**至多一个元素**振幅为 1；所以一个塔里“能承载因果序的层”正好是**不含该元素的所有层**。
- 序能力沿塔**单调衰减**（`layer_no_one_mono`，`layer_has_order_mono`）：高层可以毁掉低层的序，反之不行。
- 塔顶的序 = **所有层序的合取**，不是层序的并（`top_has_order_iff_all_layers`）。层序只能单向上行（`layerToTop_reach`），反向不保证。

---

## 4. 塔顶的地位：定理 / 条件定理 / 公设

| 塔顶的读法 | 地位 | 精确陈述 | 档 |
|---|---|---|---|
| **对象存在**（给定塔数据） | **定理** | `top_model_exists : Nonempty (AxiomA M (topType T)) ∧ Nonempty (AxiomC M (topType T))` | **B** |
| **是余极限**（最小上界） | **定理** | `top_is_colimit : top T ⊆ S ↔ ∀ i, Lᵢ ⊆ S` | **B** |
| **承载因果序** | **条件定理** | `top_has_order_iff`：顶有序 ⟺ 顶不含振幅 1 的元素 | **A** |
| **承载唯一序** | **条件定理** | 见证塔顶唯一（`witnessTower_top_order_unique`）；一般情形需 ρ 全序（G34d/e） | **A** |
| **不是自指实体** | **定理（否定）** | `witnessTower_top_no_fixed_point`、`witnessTower_top_no_self_generation` | **A** |
| **“全集”** | **不可表达 / 须公设** | Lean 的 `Type` 不能有“所有类型之并”（Girard 层面的外部事实，未形式化）；`no_surjective_self_pi` 只否定自生成满射，不等于构造出全集 | **C / External** |
| **“引力”** | **须新立公设** | 见 §5 | **C** |
| **“典范最大序”** | **条件定理 + 反例** | 条件：塔顶存在一对方向相反的相容边 ⇒ 无最大相容序（`no_maximal_of_opposite_compatible_edges`）；反例：乘积模型的 `univTower` 塔顶（`pairTower_top_no_maximal_order`） | **A** |

**一句话**：塔顶作为**对象**是定理；作为**意义**（全集、最大序、引力、自指）全部不是定理。前者 B，后者 C 或未决。

---

## 5. “引力”公设（参数化接口 + 缺口 + 代价）

### 5.1 缺口：缺的是字段本身，不是一个数值

- `AxiomA` 只有 7 个字段：`input`、`output`、`input_nodup`、`compose`、`compose_input`、`compose_output`、`compose_assoc`；
- `AxiomC` 只有 4 个字段：`amplitude`、`norm_one`、`comp_rule`、`amplitude_injective`；
- 其中 `compose` 是唯一的二元运算，`amplitude` 是唯一的数值函数，且值域在单位圆上。

所以现有字段能表达的最接近对象，只能是“关于 `compose` 的可加量”（§5.2）。**补上度规字段的代价**：要么给 `AxiomA` 加第 8 个字段（改动 474 条声明的环境，禁止）；要么在塔顶外挂一个独立结构（本文档采用后者）。因此相关结论只能是条件定理（C 档），这不是“暂未做”，而是“按现有公理体系做不到”。

### 5.2 参数化接口（任意载体）

```lean
/-- C 档公设接口：任意 `AxiomA` 模型上的加性势 -/
structure AdditivePotential (M C : Type*) [A : AxiomA M C] where
  potential : C → ℝ
  additive : ∀ a b : C, potential (A.compose a b) = potential a + potential b
```

只依赖 `compose`，**不依赖** `AxiomC` 的振幅字段——势与相位在结构上独立。

机检事实（全部 B 档，`Potential.lean`）：

| 结论 | 内容 |
|---|---|
| `AdditivePotential.zero` | 零势对**任意**模型存在 ⇒ “存在加性势”恒真，单独作为公设不增加内容 |
| `AdditivePotential.scale` | 势空间是 `ℝ`-锥（缩放保可加；加常数一般不保） |
| `additivePotential_eq_of_generates` | 若载体由 `S` 在 `compose` 下生成，则势由 `S` 上的初值唯一决定 |
| `witness_additivePotential_unique` | 见证模型（`a∘b=a+b+1`）上势空间 ≅ `ℝ`：每个 `c` 恰有一个势，`potential 0 = c` |
| `witness_additivePotential_not_unique` | 见证模型上至少有两个不同势（`c=0` 与 `c=1`） |
| `unit_additivePotential_potential_eq_zero` | 单点模型上一切加性势都是零势 |

**公设 G（引力）**：存在**非零**加性势 `P : AdditivePotential M C`（等价于 `∃ x, P.potential x ≠ 0`）；见证模型可满足（`witness_additivePotential_nonzero`）。

### 5.3 `no_determiner` 边界（防止“引力常数被推导出来”）

`witness_potential_not_determined_by_fields` 机检否定：

> 不存在函数 `f : AxiomA ℕ ℕ → (ℕ → ℝ)` 使 `f(字段) = 势` 对见证模型族的全部参数 `c` 成立。

即：字段逐字相同（同一个 `witnessAxiomA`），势值却随参数 `c` 改变。**任何“引力常数/势值被推导出来”的说法，都与这条定理冲突。** 势的数值只能以**初值**身份进入（`additivePotential_eq_of_generates` + 参数化见证）。

### 5.4 代价（四条）

1. **不是定理**：`AxiomA`/`AxiomC` 不蕴含任何势结构；使用公设 G 的结论一律 C 档，不得写成“被推出”。
2. **非零性是公设**：零势恒存在，所以真正需要假设的是“非零”；这条假设没有任何字段能验证。
3. **自由度只有 1（在见证模型上）**：`witness_additivePotential_eq` 证明 `P.potential n = (n+1)·P.potential 0`。这不是“引力被解释”，只是“若取可加翻译，它没有额外结构”。
4. **数值不受字段约束**：见 §5.3；这是 `no_determiner` 的势版本。

### 5.5 档位红线

- `AdditivePotential` 的**定义**与全部结构定理 = **B**。
- **“这就是引力” = C**，永不计入 A/B。
- 力的语义、引力语义**不得升 A**（第二轮仍遵守）。

---

## 6. 全部结论的档位表（证明什么 / 不证明什么）

| 结论（Lean 名） | 档 | 证明了什么 | 不证明什么 |
|---|---|---|---|
| `RuleTower` / `top` / `layer` / `topType` | B | 塔的形状可定义，索引无最大元也成立 | 不证明任何物理分层 |
| `top_closed` | B | 跨层 `compose` 仍落在顶内（用 `max`） | 不证明顶是“最大”模型 |
| `layerAxiomA` / `topAxiomA` | B | 层/顶都是 `AxiomA` 模型 | 不证明逐层有**不同**规则 |
| `layerAxiomC` / `topAxiomC` | B | 层/顶都是 `AxiomC` 模型（振幅单射限制保持） | 不证明商/投影下仍 `AxiomC` |
| `top_model_exists` | B | 塔顶模型存在（条件于塔数据） | 不证明“全集”存在 |
| `top_is_colimit` | B | `Set` 级余极限的最小上界性质 | 不证明 `Set` 之外任何范畴的余极限 |
| `layerToTop_injective` | B | 层到顶是单射 | 不证明它是满射 |
| `layerToTop_compose` | B | 嵌入保持 `compose` | 不证明保持 `output` 以外的语义 |
| `layerToTop_reach` | B | 层序 ⊆ 顶序（单向上行） | **不证明**顶序 = 层序之并（反向未证） |
| `layer_input_empty` / `top_input_empty` | **A** | 每层与顶的 `input ≡ []` | 不证明依赖在其他模型里也只能为空（模型内结论） |
| `layer_has_order_iff` | **A** | 层有序 ⟺ 层内无振幅 1 元素 | 不证明该层有序**唯一**（需 ρ 全序） |
| `top_has_order_iff` | **A** | 顶有序 ⟺ 顶内无振幅 1 元素 | 不证明顶有序的条件总能满足 |
| `layer_no_one_mono` / `layer_has_order_mono` | **A** | 序能力沿塔单调衰减 | 不证明高层一定能保序 |
| `top_has_order_iff_all_layers` | **A** | 顶序 = 各层序的合取（非并） | 不证明顶序等于某个层序 |
| `top_no_order_of_amp_one` | **A** | 顶含振幅 1 元素 ⇒ 顶无序 | 不证明“顶永远无序” |
| `witnessTower` / `witnessTowerTopNontrivial` | B | 存在非平凡、无穷、带 `AxiomC` 的塔 | 不证明所有塔都非平凡 |
| `witnessTower_top_no_fixed_point` | **A** | 见证塔顶无不动点 | 不证明所有塔顶都无不动点（`addModel` 有 0） |
| `witnessTower_top_no_self_generation` | **A** | 见证塔顶无自生成满射（G23 推论） | 不证明弱化语义（非满射/部分定义） |
| `witnessTower_top_reach_iff` / `_total` | B | 见证塔顶 `ρ x y ⟺ x < y`，且全序 | 不证明一般塔顶 ρ 全序 |
| `witnessTower_top_order_unique` | **A** | 见证塔顶相容严格偏序唯一（G34e 实例） | 不证明一般塔顶唯一 |
| `witnessTower_top_has_order` | **A** | 见证塔顶有序（G39b 实例） | 不证明序是唯一的（另一条单独证） |
| `no_maximal_of_opposite_compatible_edges` | **A** | 两条方向相反的相容边 ⇒ 无共同相容上界 | 不证明全体相容序都无上界 |
| `pairAxiomC_two_orders_opposite` | **A** | `AxiomC` 乘积模型上确有两条方向相反的相容序且无共同上界 | 不证明该模型“根本没有相容序” |
| `exists_axiomC_model_no_maximal_order` | **A** | 存在 `AxiomA+AxiomC` 模型无最大相容序 | 不证明所有 `AxiomC` 模型无最大序 |
| `pairTower_top_no_maximal_order` | **A** | `AxiomC` 塔的塔顶无最大相容序（反例） | 不证明该塔顶的序不唯一 |
| `AdditivePotential` / `zero` / `scale` | B | 参数化接口；零势恒存在、缩放保可加 | 不证明非零势存在（C 公设） |
| `additivePotential_eq_of_generates` | B | 势由生成集上的初值决定 | 不证明任意模型都有可描述生成集 |
| `witness_additivePotential_unique` / `_not_unique` / `_nonzero` | B | 见证模型势空间 ≅ `ℝ`；非零可满足 | 不证明势值就是引力常数 |
| `witness_potential_not_determined_by_fields` | B | **势值不是字段的函数**（`no_determiner` 势版本） | 不否定“用额外数据指定势” |
| `unit_additivePotential_potential_eq_zero` | B | 单点模型上只剩零势 | 不证明一般模型只有零势 |

**总计**：62 条声明（`Tower` 25 / `Top` 10 / `AxiomCMaximality` 8 / `Potential` 19）；**A 档 16，B 档 46，C 档 0 条**（C 只出现在公设接口说明里，不产生“定理”）。

---

## 7. 与 22 号 / 23 号文档的接口

### 7.1 与 22 号《V1 与 v23 对照》

| 22 号条目 | 塔的补充 | 建议动作（不修改原文，只登记接口） |
|---|---|---|
| §2.1 #4（V1 A3 **存在性**，C 档） | 塔顶的存在性是**构造性**的，但那是“给定塔数据”的存在，不是 V1 的 `SF[Ψ]=Ψ` 存在性；见证塔顶反而**无不动点** | 22 号 C 判定维持；补注“塔顶不提供 A3 存在性，且见证塔是反例模型” |
| §2.1 #5（A3 **唯一性**，A 档） | `weave_fixed_point_unique` 不受影响；塔层没有新增唯一性结论 | 无需改动 |
| §2.1 #7（V7 A2 自生成，按字面为假） | 塔顶的自生成满射同样被 G23 否定（顶层推论） | 22 号 D 判定维持；可加“顶层推论：`witnessTower_top_no_self_generation`” |
| §2.1 #8（V7 A3 因果偏序，B 档） | 因果序在塔里**不是公理**，而是逐层的条件（G39b）；顶层条件是 `1 ∉ range(amp)` | B 判定维持；补“分层判据”一句 |
| §2.1 #9（V7 A4 振幅，A 档） | 振幅层是塔里唯一真正可分层的字段；`norm_one` 可放宽（G41） | 无需改动，可补“限制继承” |
| §5.3 G3（`Φ` 忠实且满“未机检”） | 现在由 G23 `no_surjective_self_pi` 机检否定；塔顶层同样适用 | 22 号该条“未机检”状态可更新为“已机检否定”（仅文档口径） |

### 7.2 与 23 号《路径结论》

| 23 号条目 | 塔的补充 | 接口 |
|---|---|---|
| §5.1 `core_collapse` 冲突 | 塔把 `input ≡ []` 从“模型内”加强到“**逐层 + 顶层**” | 新增可引用条目：`layer_input_empty` / `top_input_empty` |
| §17.3 G38 / G39 | G39b 成为塔的**逐层判据**；G38（振幅决定组合）保证层间振幅一致 | 不修改结论；新增“分层版”引用 |
| §19 G34 | 塔顶唯一序的条件是 ρ 全序；见证塔顶已机检唯一 | 不修改结论；新增实例引用 |
| §23/§24 G41 / G44 | G41 允许 `norm_one` 放宽；G44 已在 `AxiomC` 环境补出反例，但**无条件外推仍不成立**（全序塔有最大序） | G44 保持 A 档；新增条件定理引用：`no_maximal_of_opposite_compatible_edges`、`pairTower_top_no_maximal_order` |
| §7 缺口表（A3 存在性等 C 档行） | 塔不填补这些行；新增一行“分层塔：对象 B / 意义 C” | 建议在缺口表加一行，注明本目录 |

### 7.3 与第 25 轮 `CSQIT_LayerCuts` 的关系（并发登记）

另一会话在本仓库新增 `CSQIT_LayerCuts/Cuts.lean`（lakefile 中“层级切口探索（第 25 轮）”）。本目录与之**并列、独立、无 import 关系**；两者若结论冲突，以各自的机检结果为准，不做合并。

---

## 8. 构建与验证记录

- 探测：开工时 WSL 内有另一会话的 `lake build CSQIT_LayerCuts` 在跑（mathlib 阶段），**全程未启动任何 `lake build`**，只做单文件 `lake env lean`。
- 单文件机检（WSL，`/mnt/d/CSQIT-v23-fix`，四个模块全部 0 error / 0 warning）：
  - `lake env lean CSQIT_LayerTower/Tower.lean`
  - `lake env lean -o .lake/build/lib/lean/CSQIT_LayerTower/Tower.olean CSQIT_LayerTower/Tower.lean`
  - `lake env lean -o .lake/build/lib/lean/CSQIT_LayerTower/Top.olean CSQIT_LayerTower/Top.lean`
  - `lake env lean CSQIT_LayerTower/AxiomCMaximality.lean`
  - `lake env lean CSQIT_LayerTower/Potential.lean`
- lakefile：`lean_lib CSQIT_LayerTower` 的 roots 为 4 个（`Tower`、`Top`、`AxiomCMaximality`、`Potential`），既有 lib 条目未改。
- 未完成项：全量 `lake build CSQIT_LayerTower` 仍未跑（并发会话未结束）；结束后可独占复核。

---

## 9. 遗留与开放点（如实登记，不兜底）

1. **G44 的 `AxiomC` 实例：已闭合（第二轮）。** `pairAxiomC_two_orders_opposite` + `pairTower_top_no_maximal_order` 给出反例；剩下的开放点只是“哪些塔顶满足该条件”——这需要逐塔检查，不是全局定理。
2. **“顶序 = 层序之并”的否证未给出具体塔**：只证明了 `层序 ⊆ 顶序`（`layerToTop_reach`）；反向反例未形式化。
3. **一般载体的可加势：已参数化（第二轮）。** `AdditivePotential M C` 不绑定载体；`additivePotential_eq_of_generates` 给出“由初值决定”的一般形式。
4. **度规/曲率字段：按现有公理体系补不出。** `AxiomA` 7 字段 + `AxiomC` 4 字段中，唯一的二元运算是 `compose`，唯一的数值函数是单位圆上的 `amplitude`；要补度规字段，要么改 `AxiomA`（禁止），要么外挂结构（本文档做法，代价 = 全部条件定理 / C 档）。这不是“未做”，而是“做不到”。
5. **`Simple` / `NonSym` 范畴的塔**：未定义、未证明；本文档只给出“不采用”的理由。
6. **“全集”的 Lean 层面不可能性**：只以外部事实（Girard）登记，未形式化；`no_surjective_self_pi` 只覆盖“自生成满射”。
7. **一般载体的非零势存在性**：见证模型可满足，但“任意模型都有非零势”是**假**的（单点模型只有零势，`unit_additivePotential_potential_eq_zero`）；公设 G 必须显式带上“该模型上存在非零势”。

---

## 10. 复现命令（WSL）

```bash
cd /mnt/d/CSQIT-v23-fix
export GIT_CEILING_DIRECTORIES=/mnt/d
lake env lean CSQIT_LayerTower/Tower.lean
lake env lean -o .lake/build/lib/lean/CSQIT_LayerTower/Tower.olean CSQIT_LayerTower/Tower.lean
lake env lean -o .lake/build/lib/lean/CSQIT_LayerTower/Top.olean CSQIT_LayerTower/Top.lean
lake env lean CSQIT_LayerTower/AxiomCMaximality.lean
lake env lean CSQIT_LayerTower/Potential.lean
# 独占时（无并发会话）可跑全量：
lake build CSQIT_LayerTower
```

> 运行前先确认无并发 `lake build`：`ps -eo cmd | grep -Ei 'lake|lean' | grep -v grep`。
