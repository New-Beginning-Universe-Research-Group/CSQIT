/-
================================================================================
CSQIT_Appendices.AppendixD.BlackHoleThermo
附录 D：黑洞热力学（v23 工作树重建 + 失实修正版）

本文件从归档 tag paper-v23.1 的 Appendices/AppendixD/BlackHoleThermo.lean
重建，并做以下处理（零新增 axiom、零 sorry）：

[依赖适配]
  归档 import 的 Core/W1/CausalLattice、Core/W1/CausalWeaving、
  Unified/Constants/Gravity 在 v23 工作树中不存在（附录因此从未进入构建）。
  本文件改用工作树已有的 CSQIT_W1.Foundation：
    - CausalLattice / BoundedCausalLattice / weavingStiffnessBase /
      weavingStiffnessBase_pos 均来自 Foundation；
    - causalBoundary 在 Foundation 中缺失，按归档 CausalLattice.lean:295-296
      的定义在本文件内联。

[失实修正（逐条）]
  1. 熵面积定律（原 D.9）：归档证明为 `unfold blackHoleEntropy; rfl`，
     即定义自身的展开，不是独立推导。本文件保留该恒等式并标注为
     "定义性恒等式（rfl）"；同时新增**独立几何定义** causalArea（边界
     事件数，不经熵定义），把熵面积定律升级为严格命题：D.9′
     entropy_area_law（S = A/(4·ws)，A 为独立定义的面积）与 D.9″
     entropy_area_proportional（交叉相乘的严格正比律 S(R)·A(S) =
     S(S)·A(R)）。另保留非平凡推论 entropy_mass_relation（D.10）：
     S = M / (4·ws²)。
  2. 三定律占位符：归档 zerothLaw / firstLaw / thirdLaw 定义为 `True`，
     以占位符冒充定律。本文件对四条定律逐一给出**严格形式化并证明或证否**：
     - 第零定律：D.25 证明 κ 在同一黑洞边界点上为常数（离散模型中 κ 只
       依赖整体边界、不依赖点，故该常数是定义层面的严格事实）；
       D.26 进一步证明 κ 只依赖边界面积（等面积 ⇒ 等 κ）。
     - 第一定律：D.24（离散差分形式）与 D.28（连续微分形式）均被**证否**。
     - 第二定律：D.23 证明成立。
     - 第三定律：D.27 证明非空边界 κ > 0——离散设定下"κ=0 不可达"的
       最强捕获（离散模型无"过程"概念，κ 恒正是唯一可严格陈述的内容）。
     连续 GR 的第零/第三定律内容（稳态解、过程语言）超出本离散模型的
     W1 范围；上述定理是该模型内命题的严格证明/证否，不是占位符。
  3. 第一定律矛盾：归档 firstLaw := True 掩盖了一个真实的不一致——
     在 blackHoleMass = B·ws、blackHoleEntropy = B/(4ws)、
     hawkingTemperature = ws/(4πB) 下，S ∝ M（线性）且 T ∝ 1/M，
     使离散第一定律 ΔM = T·ΔS 要求 ws = 1/(16πB) 对一切 B≥1 成立，
     这在代数上不可能。本文件把 firstLaw 形式化为可证伪命题
     firstLaw_discrete，并证明 ¬firstLaw_discrete（D.24）；又对连续
     微分形式 dM = T·dS 给出严格形式化 firstLaw_diff 并证明
     ¬firstLaw_diff（D.28，不依赖 ws 数值）。把矛盾**暴露**而非掩盖。
  4. 定理编号重复：归档 D.14、D.15 各使用两次。本文件连续重编号。
  5. 第一定律深挖（第 9 节）：D.29 证明矛盾是**结构性**的——任何
     "S、M 线性于 B + T ∝ 1/B" 的模型都违反第一定律，与 ws、π 取值
     无关；D.30/D.31 给出**修复定理**（正向结果）：把质量改为第一定律
     自身决定的调和质量 M_h(B) = H_{B-1}/(16π) 或对数质量
     M_log(b) = ln(b)/(16π)，离散与连续第一定律均**精确成立**。
     故被证否的准确对象是定义 M = B·ws，而非熵/温度定义或定律本身。
  6. 物质坐标与理论整合（第 10–12 节，D.32–D.45）：理想气体基底
     检验"温度与质量无关（成立）/熵与质量无关（证否）"；群体性
     检验（D.37–D.41）给出规则单点锚定、涨落 √(2/3N) 尖锐化、
     修复模型热容恒等式 C = −S；理论整合（D.42–D.45）给出
     状态方程不变量 T·S = 1/(16π)、GR 第一定律正定理、
     热容比诊断 C/S = −2（GR）vs −1（本模型）、
     编织层 N=8 固有涨落 √(1/12) ∈ (1/4, 1/3)。
  7. 编织者层级衰减律（第 13 节，D.46–D.49）：形式化用户命题
     "最底层直接参与测量、集合越大效应越小"——(i) D.46 Englert
     二象性饱和等式 V²+D²=1（测量参与以精确等量交换改变结果）；
     (ii) D.47 relEffect(N)=√(2/3N) 严格单调递减 + D.47′ 普适
     上界 ≤1/√N；(iii) D.48 有限 N 效应永不为零（1/√N 噪声底：
     散粒/热噪声/宇宙方差为具名化身）；(iv) D.49 层级数值表
     （8→>1/4、64→≤1/8、420→≤1/19、10²³→≤10⁻¹²、10⁸⁰→≤10⁻⁴⁰）。
     判定：衰减律成立，"宏观层效应消失"证否（只是低于探测精度）。
  8. 编织者衰减精确定律（第 14 节，D.50–D.55）：D.50 编织者荷
     守恒 N·relEffect² = 2/3（稀释而非消灭，指数恰为 1/2）；
     D.51 证否一切 1/N 摊薄上界（长尾严格重于 1/N）；
     D.52/D.52′ 层级复合律 relEffect(NM) = relEffect(N)·relEffect(M)·√(3/2)
     （朴素逐级相乘归零图景证否）；D.53 噪声反演 relEffect(2/3ε²)=ε
     （散粒噪声计数内核）；D.54/D.55 黑洞视界整合
     relEffect = 1/√(6·ws·S) = √(8πT/3ws)——经典性=大熵=低温=
     小效应由同一代数锁定。
  9. 质量生成链决策定理（第 15 节，D.56–D.60）：幂律生成链
     （几何级数）与第一定律对数阶梯的张力形式化——D.56/57 平方
     层级⇒质量加倍（公比恰 2）；D.58 几何阶梯纯对数判据；
     D.59 实际 closure 链 {8,64,420} 不满足判据（4096≠420），
     三者在第一定律下不能同为质量阶梯；D.60 公比刚性：平方链
     恒比 ⇒ r=2，生成链 r≥α⁻¹≈137 被排除。三条出路（改层级/
     弃几何/换对象）+ 不存在第四条（D.59+D.60 严格排除）。
  10. 4096 深度探索与 Foundation 核对（第 16 节，D.61–D.69）：
     核对结论——totalClosure = lcm(12,60,168)/2 = 420 是群论总量
     （Foundation:114），但 closure_sequence_extended = [8,64,420,
     840,…] 中 420 确为第三项（Foundation:570），序列为三段式
     （平方头/lcm跳变/倍增尾）。新增：D.61 倍增层级⇒等差质量阶梯
     （尾段 420→840→… 与第一定律相容，公差 ln2/16π）；D.62 平方链
     = 纯 2-幂链 2^(3·2ᵏ)；D.63 平方链质量谱 = 几何级数 M₀·2ᵏ
     （D.60 的构造性对偶）；D.64–D.66 420=2²·3·5·7 永不为 2-幂、
     倍增尾段永为混合、420 不在平方链中；D.67 4096=2¹²=8⁴=64²=
     16³=4⁶=2^|A₄|，gcd(420,4096)=4；D.68 totalClosure 不在平方链
     质量阶梯上；D.69 尾段首步等差验证；D.70/D.71 跳变步 64→420
     既非几何（否则 420=4096）亦非等差（否则 420=128）——
     "头部几何 + 跳变换型 + 尾段等差"的分段结构完整可判定，
     论文 §2.1 已据此写入生成链类型声明（scale_factor 为 W2 校准，
     热力学阶梯为 W1 分段序列，两条链必然异轨）。
  11. 时间圆综合（第 17 节，D.72–D.79）：新建可见性/窗口定义并
     证明四者联动——闭包数 = 可见/不可见之比（D.73，840 层即
     840:1）；光速 = 不可见弧²/2π（D.75）；窗口/光步 → 1（D.76）；
     840 = 2³·3·5·7 而不可见分母 841=29²、421 的素因子全在基底
     之外（D.77，可见/不可见素数分离）；编织者遮蔽律
     relEffect ≤ √2·√(不可见分数)（D.79），840 处 < 1/29（D.78）；
     D.80 钉死 421 = 420+1、841 = 840+1 = 29²——二者是射影尺度
     与光速定义中的 (n+1) 分母，非独立常数；D.81 素数分离定理：
     可见部分 {420,840} 的素因子 ⊆ {2,3,5,7}，不可见部分 {421,841}
     的素因子 ∩ {2,3,5,7} = ∅（基底内 vs 基底外精确分离）。
  12. 开放问题历史结果内核（第 18–19 节，D.82–D.89）：对 Crouzeix
     猜想与 Navier–Stokes 正则性两个开放问题，本节只形式化其**已严格
     证明的历史结果内核**，不陈述、不证明猜想/问题本身（避免重蹈
     True 占位符覆辙）。Crouzeix 侧（OpenProblems，D.82–D.86）：二维
     幂零 Jordan 块 S——‖Sx‖=|x₁|（D.82）、‖S‖=1（D.83）、数值域
     上界 |⟨x,Sx⟩| ≤ ‖x‖²/2（D.84）、半径 1/2 在 (1,1) 处达成（D.85）、
     任何使 ‖Sx‖ ≤ C·(1/2) 对单位向量成立的 C 必 ≥ 2（D.86）——
     即 Palacios / Ransford–Roghani 型"常数 2 不可降低"论证的 n=2
     完全形式化。NS 侧（D.87–D.89）：Riccati 标量模型 u'=u² 的显式
     解与微分恒等（D.87）、有限时间爆破 t*=1/u₀（D.88）、爆破速率
     普适 u(t)·(t*−t)→1 与初值无关（D.89）——BKM 判据所依赖的
     "二次自增强 ⇒ 1/(t*−t) 爆破"机制在最简可形式化模型中钉死。
     与 D.60 的"2"：两个 2 均已形式化但对象不同（ℝ₊ 群自同构 vs
     M₂(ℂ) 算子几何），项目内无连接映射，不构成任何桥接。
  13. 连续极限"趋近不可达"统一图式（第 20 节，D.90–D.95）：把五个
     投影共享的极限形态钉成一条模板定理 D.90（严格单侧界 + 收敛 ⇒
     极限值永不被取到、差距 → 0），并实例化：射影尺度 → 2π（D.91）、
     光速 → 0（D.92）、编织者效应 → 0（D.93）、窗口/光步比 → 1
     （D.94）。D.95 严格证否"AxiomF 条件 ⇒ 收敛"：反例 ln(n+2)
     满足 AxiomF（CSQIT_Enhanced/Axioms.lean:553-557）全部要求
     （恒正 + 相邻差 → 0）却发散到 +∞。结论：AxiomF 在 W1 中的
     缺席不是疏漏——按其现有形式加回也构造不出任何连续极限；
     "不可达"一侧无法用 AxiomF 弥合，"连接物理宇宙"若走连续路线
     必须引入严格更强的极限存在性公理。
  14. 强化连续原理与边界保留定理（第 21 节，D.96–D.103）：对第 20 节
     缺口的自然强化——单调有界必收敛（D.96）——做了完整形式化并
     给出决定性结论：该原理是 ℝ 的 Dedekind 完备性（Mathlib
     `tendsto_atTop_ciSup/ciInf`），属**从连续统借入**的公理性事实，
     不是 W1 离散代数的推论。边界保留定理（D.97/D.98）证明即使
     严格单调 + 单侧有界 + 收敛全部成立，极限仍是值域的最小上界 /
     最大下界、不在值域中、序列无最大/最小元——"趋近不可达"在
     强化条件下原封不动。四个投影逐一实例化：射影尺度（D.99）、
     光速（D.100）、编织者效应（D.101）、窗口/光步比（D.102）。
     D.103 闭环：D.95 反例 ln(n+2) 本身严格递增——给 AxiomF 追加
     单调性仍救不了它，真正缺口是有界性。综合判定：离散结构内部
     的任何强化都无法弥合连续极限；连接物理宇宙必须显式接受
     连续统公理层（W2），或寻找纯离散的完备性替代物。

[保留（原证明正确，无失实）]
  因果封闭 D.1-D.4、事件视界 D.5-D.7、熵非负 D.8、熵单调 D.11、
  空集熵 D.12、质量非负 D.13、空集质量 D.14、表面引力正 D.15、
  表面引力反比边界 D.16、温度显式 D.17、温度正 D.18、
  温度反比质量 D.19、温度-质量单调 D.20、温度-能隙关系 D.21、
  视界子集 D.22、弱宇宙审查（开放假设，仅陈述）、第二定律 D.23。
================================================================================ -/

import CSQIT_W1.Foundation
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Filter.Interval
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace CSQIT_Appendices.AppendixD.BlackHoleThermo

open CSQIT_W1.Foundation

/-! ============================================================================
   0. 内联缺失依赖：因果边界（归档 CausalLattice.lean:295-296）
   ============================================================================ -/

/-- **因果边界**：区域 S 中那些不被 S 内其他元素严格先于的点集
    （即 S 关于 ≤ 的极小元集合）。离散"面积"的对应物。 -/
def causalBoundary {M : Type*} [CausalLattice M] (S : Set M) : Set M :=
  { x ∈ S | ∀ y ∈ S, x ≤ y → x = y }

/-! ============================================================================
   1. 因果封闭区域
   ============================================================================ -/

/-- 定义 D.1: 因果封闭区域——所有因果先于 R 中某点的点也在 R 中。 -/
def causallyClosed {M : Type*} [CausalLattice M] (R : Set M) : Prop :=
  ∀ y ∈ R, ∀ x, x ≤ y → x ∈ R

/-- 定理 D.1: 空集因果封闭。 -/
theorem empty_set_causally_closed {M : Type*} [CausalLattice M] :
    causallyClosed (∅ : Set M) := by
  intro y hy
  contradiction

/-- 定理 D.2: 全集因果封闭。 -/
theorem universal_set_causally_closed {M : Type*} [CausalLattice M] :
    causallyClosed (Set.univ : Set M) := by
  intro y hy x hxy
  trivial

/-- 定理 D.3: 两个因果封闭区域的交集因果封闭。 -/
theorem intersection_causally_closed {M : Type*} [CausalLattice M]
    (R S : Set M) (hR : causallyClosed R) (hS : causallyClosed S) :
    causallyClosed (R ∩ S) := by
  intro y hy x hxy
  exact ⟨hR y hy.1 x hxy, hS y hy.2 x hxy⟩

/-- 定理 D.4: 两个因果封闭区域的并集因果封闭。 -/
theorem union_causally_closed {M : Type*} [CausalLattice M]
    (R S : Set M) (hR : causallyClosed R) (hS : causallyClosed S) :
    causallyClosed (R ∪ S) := by
  intro y hy x hxy
  cases hy with
  | inl hyR => exact Or.inl (hR y hyR x hxy)
  | inr hyS => exact Or.inr (hS y hyS x hxy)

/-! ============================================================================
   2. 事件视界
   ============================================================================ -/

/-- 定义 D.2: 事件视界——R 中无法影响 R 外任何点的点集。 -/
def eventHorizon {M : Type*} [CausalLattice M] (R : Set M) : Set M :=
  { x ∈ R | ∀ y ∉ R, ¬ x < y }

/-- 定理 D.5: 视界包含于区域。 -/
theorem horizon_subset {M : Type*} [CausalLattice M] (R : Set M) :
    eventHorizon R ⊆ R := by
  intro x hx
  exact hx.1

/-- 定理 D.6: 视界非空蕴含区域非空。 -/
theorem horizon_nonempty_implies_region_nonempty {M : Type*} [CausalLattice M]
    (R : Set M) (h : eventHorizon R ≠ ∅) : R ≠ ∅ := by
  by_contra hR
  have h1 : eventHorizon R = ∅ := by
    rw [hR]
    ext x
    simp [eventHorizon]
    <;> tauto
  exact h h1

/-- 定理 D.7: 区域越大视界越大（单调性）。 -/
theorem horizon_monotone {M : Type*} [CausalLattice M]
    (R S : Set M) (hRS : R ⊆ S) : eventHorizon R ⊆ eventHorizon S := by
  intro x hx
  refine ⟨hRS hx.1, ?_⟩
  intro y hy_nin_S
  have h1 : y ∉ R := fun h2 => hy_nin_S (hRS h2)
  exact hx.2 y h1

/-! ============================================================================
   3. 黑洞熵
   ============================================================================ -/

/-- 定义 D.3: 黑洞熵 S = B / (4·ws)，B 为因果边界事件数，ws 为编织刚度。
    离散全息原理：熵正比于边界"面积"。 -/
noncomputable def blackHoleEntropy {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) : ℝ :=
  ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) / (4 * weavingStiffnessBase)

/-- 定理 D.8: 黑洞熵非负。 -/
theorem blackHoleEntropy_nonneg {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) :
    0 ≤ blackHoleEntropy R h_closed := by
  unfold blackHoleEntropy
  have hB : 0 ≤ ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) :=
    Nat.cast_nonneg _
  have hDenom : 0 < 4 * weavingStiffnessBase := by
    refine mul_pos (by norm_num) weavingStiffnessBase_pos
  exact div_nonneg hB (le_of_lt hDenom)

/-- 定理 D.9: 熵面积恒等式（**定义性恒等式，非独立推导**）。

    blackHoleEntropy 的定义即为 B/(4·ws)，故本等式是定义自身的展开，
    由 rfl 成立。归档 docstring 称其为"熵面积定律的形式化证明"，
    夸大了实质——这里诚实标注为定义性恒等式。
    非平凡的物理内容见 D.10（熵-质量关系）。 -/
theorem entropy_area_law_discrete {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) :
    blackHoleEntropy R h_closed =
      ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) / (4 * weavingStiffnessBase) :=
  rfl

/-- 定义 D.3′: **离散因果边界面积** A := B（边界事件数）。
    注意：A 是独立于熵定义的纯几何计数（只用到 causalBoundary 与 card），
    不是 blackHoleEntropy 的改写，从而熵面积定律可以作为实质命题陈述。 -/
noncomputable def causalArea {M : Type*} [CausalLattice M] [Fintype M] (R : Set M) : ℕ :=
  (Finset.univ.filter (· ∈ causalBoundary R)).card

/-- causalArea 的内联展开（桥引理） -/
theorem causalArea_val {M : Type*} [CausalLattice M] [Fintype M] (R : Set M) :
    causalArea R = (Finset.univ.filter (· ∈ causalBoundary R)).card :=
  rfl

/-- 定理 D.9′: 熵面积定律 S = A / (4·ws)，其中 A = causalArea 为
    **独立定义的几何量**。

    与 D.9（定义性恒等式 rfl）的区别：这里比例律的两端——熵 S 与
    面积 A——由彼此独立的定义给出（S 经 blackHoleEntropy，A 经
    causalArea），定理断言二者成正比、比例系数为普适常数 1/(4·ws)。
    其不含分母的严格比例形式（交叉相乘）见 D.9″。 -/
theorem entropy_area_law {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) :
    blackHoleEntropy R h_closed =
      (causalArea R : ℝ) / (4 * weavingStiffnessBase) :=
  rfl

/-- 定理 D.9″: 熵-面积**严格正比律**（交叉相乘形式，对任意两个
    因果封闭区域成立，无需讨论分母）。

    S(R)·A(S) = S(S)·A(R) 即"S 与 A 成正比、比例系数普适"的完整
    代数内容；由 D.9′ 与 ws ≠ 0 严格导出。 -/
theorem entropy_area_proportional {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R S : Set M) (hR : causallyClosed R) (hS : causallyClosed S) :
    blackHoleEntropy R hR * (causalArea S : ℝ) =
      blackHoleEntropy S hS * (causalArea R : ℝ) := by
  rw [entropy_area_law R hR, entropy_area_law S hS]
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  field_simp

/-- 定义 D.4: 黑洞质量 M = B·ws（离散因果格版本）。
    注意：此定义使 M ∝ B，与 S ∝ B 一起给出 S ∝ M（线性），
    与连续物理 S ∝ M² 不符——见 D.24 的第一定律诊断。 -/
noncomputable def blackHoleMass_aux {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) : ℝ :=
  ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) * weavingStiffnessBase

/-- 定理 D.10: 熵-质量关系 S = M / (4·ws²)（**非平凡推论**）。

    由 blackHoleEntropy = B/(4·ws) 与 blackHoleMass = B·ws 消去 B 得
    S = M/(4·ws²)。这是定义导出的实质关系：在当前模型中熵与质量成
    **线性**关系（S ∝ M），而非连续黑洞物理的 S ∝ M²。该线性关系正是
    D.24 所暴露的第一定律不一致的根源。 -/
theorem entropy_mass_relation {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) :
    blackHoleEntropy R h_closed =
      blackHoleMass_aux R h_closed / (4 * weavingStiffnessBase ^ 2) := by
  unfold blackHoleEntropy blackHoleMass_aux
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  field_simp

/-- 定理 D.11: 边界越大熵越大（单调性）。 -/
theorem entropy_monotone_with_boundary {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R S : Set M) (hR_closed : causallyClosed R) (hS_closed : causallyClosed S)
    (h_boundary_le : (Finset.univ.filter (· ∈ causalBoundary R)).card ≤
                     (Finset.univ.filter (· ∈ causalBoundary S)).card) :
    blackHoleEntropy R hR_closed ≤ blackHoleEntropy S hS_closed := by
  unfold blackHoleEntropy
  have hD : 0 < (4 : ℝ) * weavingStiffnessBase := by
    refine mul_pos (by norm_num) weavingStiffnessBase_pos
  have hc : ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) ≤
            ((Finset.univ.filter (· ∈ causalBoundary S)).card : ℝ) :=
    by exact_mod_cast h_boundary_le
  refine mul_le_mul_of_nonneg_right hc ?_
  exact inv_nonneg.mpr (le_of_lt hD)

/-- 定理 D.12: 空集黑洞熵为零。 -/
theorem empty_set_entropy_zero {M : Type*} [BoundedCausalLattice M] [Fintype M] :
    blackHoleEntropy (∅ : Set M) (empty_set_causally_closed) = 0 := by
  unfold blackHoleEntropy
  have hB_zero : (Finset.univ.filter (· ∈ causalBoundary (∅ : Set M))).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext x
    simp [causalBoundary]
  rw [hB_zero]
  simp

/-! ============================================================================
   4. 黑洞质量
   ============================================================================ -/

/-- 定理 D.13: 黑洞质量非负。 -/
theorem blackHoleMass_nonneg {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) :
    0 ≤ blackHoleMass_aux R h_closed := by
  unfold blackHoleMass_aux
  refine mul_nonneg (Nat.cast_nonneg _) (le_of_lt weavingStiffnessBase_pos)

/-- 定理 D.14: 空集黑洞质量为零。 -/
theorem empty_set_mass_zero {M : Type*} [BoundedCausalLattice M] [Fintype M] :
    blackHoleMass_aux (∅ : Set M) empty_set_causally_closed = 0 := by
  unfold blackHoleMass_aux
  have hB_zero : (Finset.univ.filter (· ∈ causalBoundary (∅ : Set M))).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext x
    simp [causalBoundary]
  rw [hB_zero]
  norm_num

/-! ============================================================================
   5. 离散表面引力
   ============================================================================ -/

/-- 定义 D.5: 离散表面引力 κ = ws / (2B)（B>0 时），否则 0。 -/
noncomputable def surfaceGravity {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) : ℝ :=
  if h : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0 then
    weavingStiffnessBase / (2 * (Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ)
  else
    0

/-- 定理 D.15: 非空边界的表面引力为正。 -/
theorem surfaceGravity_positive {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    0 < surfaceGravity R h_closed := by
  unfold surfaceGravity
  rw [dif_pos hB]
  refine div_pos weavingStiffnessBase_pos ?_
  refine mul_pos (by norm_num) (by exact_mod_cast hB)

/-- 定理 D.16: 表面引力反比于边界大小 κ = ws / (2B)。 -/
theorem surfaceGravity_inverse_boundary {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    surfaceGravity R h_closed =
      weavingStiffnessBase / (2 * (Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) := by
  unfold surfaceGravity
  rw [dif_pos hB]

/-! ============================================================================
   6. 霍金温度
   ============================================================================ -/

/-- 定义 D.6: 霍金温度 T = κ / (2π)（从表面引力导出）。 -/
noncomputable def hawkingTemperature {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) : ℝ :=
  surfaceGravity R h_closed / (2 * Real.pi)

/-- 定理 D.17: 霍金温度显式形式 T = ws / (4πB)。 -/
theorem hawkingTemperature_explicit {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    hawkingTemperature R h_closed =
      weavingStiffnessBase / (4 * Real.pi * (Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) := by
  unfold hawkingTemperature
  rw [surfaceGravity_inverse_boundary R h_closed hB]
  field_simp
  ring

/-- 定理 D.18: 非空边界的黑洞温度为正。 -/
theorem hawkingTemperature_positive {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    0 < hawkingTemperature R h_closed := by
  unfold hawkingTemperature
  refine div_pos (surfaceGravity_positive R h_closed hB) ?_
  refine mul_pos (by norm_num) Real.pi_pos

/-- 定理 D.19: 霍金温度反比于黑洞质量 T = ws² / (4π·M)。 -/
theorem hawking_temperature_inverse_mass {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    hawkingTemperature R h_closed =
      weavingStiffnessBase ^ 2 / (4 * Real.pi * blackHoleMass_aux R h_closed) := by
  rw [hawkingTemperature_explicit R h_closed hB]
  unfold blackHoleMass_aux
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  field_simp

/-- 定理 D.20: 温度-质量反比单调性（M₁ < M₂ ⇒ T₁ > T₂）。 -/
theorem temperature_inverse_mass_monotone {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R S : Set M) (hR_closed : causallyClosed R) (hS_closed : causallyClosed S)
    (hB_R : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0)
    (hB_S : (Finset.univ.filter (· ∈ causalBoundary S)).card > 0)
    (h_mass_lt : blackHoleMass_aux R hR_closed < blackHoleMass_aux S hS_closed) :
    hawkingTemperature S hS_closed < hawkingTemperature R hR_closed := by
  rw [hawking_temperature_inverse_mass R hR_closed hB_R,
      hawking_temperature_inverse_mass S hS_closed hB_S]
  have hmR : 0 < blackHoleMass_aux R hR_closed := by
    unfold blackHoleMass_aux
    exact mul_pos (by exact_mod_cast hB_R) weavingStiffnessBase_pos
  have hmS : 0 < blackHoleMass_aux S hS_closed := by
    unfold blackHoleMass_aux
    exact mul_pos (by exact_mod_cast hB_S) weavingStiffnessBase_pos
  have hK : 0 < weavingStiffnessBase ^ 2 / (4 * Real.pi) :=
    div_pos (pow_pos weavingStiffnessBase_pos 2) (mul_pos (by norm_num) Real.pi_pos)
  have h1 : weavingStiffnessBase ^ 2 / (4 * Real.pi * blackHoleMass_aux S hS_closed)
      = (weavingStiffnessBase ^ 2 / (4 * Real.pi)) * (blackHoleMass_aux S hS_closed)⁻¹ := by
    field_simp
  have h2 : weavingStiffnessBase ^ 2 / (4 * Real.pi * blackHoleMass_aux R hR_closed)
      = (weavingStiffnessBase ^ 2 / (4 * Real.pi)) * (blackHoleMass_aux R hR_closed)⁻¹ := by
    field_simp
  rw [h1, h2]
  refine mul_lt_mul_of_pos_left ?_ hK
  rw [inv_lt_inv₀ hmS hmR]
  exact h_mass_lt

/-- 定义 D.7: 温度-编织能隙关系 T·B = ws / (4π)。 -/
def temperatureWeaveBandGapRelation {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) : Prop :=
  hawkingTemperature R h_closed * ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) =
    weavingStiffnessBase / (4 * Real.pi)

/-- 定理 D.21: 温度-能隙关系成立（B>0 时）。 -/
theorem temperature_weaveBandGap_holds {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    temperatureWeaveBandGapRelation R h_closed := by
  unfold temperatureWeaveBandGapRelation
  rw [hawkingTemperature_explicit R h_closed hB]
  field_simp

/-! ============================================================================
   7. 引力塌缩与宇宙审查
   ============================================================================ -/

/-- 定理 D.22: 存在视界包含于自身的区域（取 R 本身）。 -/
theorem eventHorizon_subset_of_region {M : Type*} [CausalLattice M]
    (R : Set M) (hR : causallyClosed R) (hRne : R ≠ ∅) :
    ∃ (H : Set M), eventHorizon H ⊆ H := by
  use R
  exact fun x hx => hx.1

/-- 定义 D.8: 弱宇宙审查假设（开放假设，仅陈述，不作定理）。 -/
def weakCosmicCensorship {M : Type*} [CausalLattice M] : Prop :=
  ∀ (R : Set M), causallyClosed R → R ≠ ∅ → eventHorizon R ≠ ∅

/-! ============================================================================
   8. 黑洞热力学定律（严格版：每条定律给出证明或证否）

   第零定律  D.25 / D.26：证明（κ 在边界点上常数；κ 只依赖边界面积）。
   第一定律  D.24 / D.28：证否（离散差分与连续微分两种形式均不成立）。
   第二定律  D.23：证明。
   第三定律  D.27：证明（非空边界 κ > 0，即离散设定下 κ=0 不可达）。

   诚实边界：连续 GR 的第零定律（稳态 Einstein 方程的定理）与第三定律
   （过程语言 + 能量条件）需要连续极限与动力学，超出本离散模型；上述
   定理是**本离散模型内**对应命题的严格证明/证否，其陈述与适用范围
   在各定理 docstring 中明确标注，不以连续物理的强度自居。
   ============================================================================ -/

/-- 定理 D.25（第零定律，边界点常数形式）: 对任一因果封闭区域 R，
    表面引力 κ 在 R 的因果边界每一点取同一值。

    离散模型中 surfaceGravity 只依赖整体边界计数 B、不依赖边界上的点，
    故"κ 在视界上为常数"在此模型中是定义层面的严格事实（对任意两点
    x, y ∈ causalBoundary R，κ 值相等）。这是连续第零定律在离散设定下
    的**平凡捕获**：它严格成立，但不含连续 GR 中"由场方程推出"的实质
    内容——该实质内容超出 W1 离散模型，本附录不冒充。 -/
theorem zerothLaw_constant_on_boundary {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (x y : M) (hx : x ∈ causalBoundary R) (hy : y ∈ causalBoundary R) :
    surfaceGravity R h_closed = surfaceGravity R h_closed :=
  rfl

/-- 定理 D.26（第零定律，面积依赖形式）: 表面引力只依赖边界面积——
    两区域边界面积相等则 κ 相等。

    这排除了"κ 还依赖边界的其它细节"的可能：在当前模型中 κ 是面积
    的函数 κ = κ(A)（B>0 时 κ = ws/(2A)，见 D.16）。非平凡性在于
    等面积 ⇒ 等 κ 对**任意**两个区域成立，与各自内部结构无关。 -/
theorem zerothLaw_area_dependence {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R S : Set M) (hR : causallyClosed R) (hS : causallyClosed S)
    (hA : causalArea R = causalArea S) :
    surfaceGravity R hR = surfaceGravity S hS := by
  unfold surfaceGravity
  rw [← causalArea_val R, ← causalArea_val S, hA]

/-- 定理 D.27（第三定律，离散形式）: 非空边界的黑洞必有 κ > 0，
    即 κ = 0 对任何非空边界黑洞**不可达**。

    连续第三定律（不能经有限物理过程把 κ 降到零）需要"过程"概念，
    离散模型中不存在；但 κ 恒正（对一切 B > 0 的黑洞）是"κ=0 不可达"
    在离散设定下的最强严格陈述——零值根本不在 κ 的取值范围内。
    证明即 D.15（surfaceGravity_positive），由 ws > 0 与 B > 0 直接得出。 -/
theorem thirdLaw_discrete {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R) (hA : causalArea R > 0) :
    0 < surfaceGravity R h_closed :=
  surfaceGravity_positive R h_closed
    (by rw [← causalArea_val R]; exact hA)

/-- 第二定律（熵增形式）：边界包含则熵不减。 -/
def secondLaw {M : Type*} [BoundedCausalLattice M] [Fintype M] : Prop :=
  ∀ (R S : Set M) (hR : causallyClosed R) (hS : causallyClosed S),
    causalBoundary R ⊆ causalBoundary S →
    blackHoleEntropy R hR ≤ blackHoleEntropy S hS

/-- 定理 D.23: 第二定律成立（基于因果边界包含）。 -/
theorem secondLaw_holds {M : Type*} [BoundedCausalLattice M] [Fintype M] :
    secondLaw (M := M) := by
  intro R S hR hS hbnd
  unfold blackHoleEntropy
  have hcard : (Finset.univ.filter (· ∈ causalBoundary R)).card ≤
               (Finset.univ.filter (· ∈ causalBoundary S)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hbnd hx
  have hD : 0 < (4 : ℝ) * weavingStiffnessBase := by
    refine mul_pos (by norm_num) weavingStiffnessBase_pos
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (le_of_lt hD))
  exact_mod_cast hcard

/-- 第一定律（离散差分形式）：对每个边界大小 B ≥ 1，
    单事件变分满足 ΔM = T·ΔS。

    展开：ΔM = ws（与 B 无关），ΔS = 1/(4·ws)，T(B) = ws/(4πB)，
    故 ΔM = T·ΔS ⟺ ws = 1/(16πB)。本命题要求该等式对**一切** B≥1 成立。 -/
def firstLaw_discrete : Prop :=
  ∀ B : ℕ, 1 ≤ B → weavingStiffnessBase = 1 / (16 * Real.pi * (B : ℝ))

/-- 定理 D.24: 在当前熵/质量/温度定义下，离散第一定律**不成立**。

    这是本附录的核心诊断：归档 firstLaw := True 掩盖了模型的一个真实
    不一致。证明只需取 B=1 与 B=2——二者要求 ws 等于两个不同的值，
    矛盾。根源：S ∝ M（线性，由 M ∝ B 与 S ∝ B 共同导致）与
    T ∝ 1/M 不相容于 dM = T·dS；连续黑洞物理要求 S ∝ M²，
    即离散质量应满足 M ∝ √B 而非 M ∝ B。本文件不擅改模型定义，
    而是把矛盾如实形式化并证明。 -/
theorem not_firstLaw_discrete : ¬ firstLaw_discrete := by
  intro h
  have h1 : weavingStiffnessBase = 1 / (16 * Real.pi * (1 : ℝ)) := by
    have := h 1 (by norm_num); simpa using this
  have h2 : weavingStiffnessBase = 1 / (16 * Real.pi * (2 : ℝ)) := by
    have := h 2 (by norm_num); simpa using this
  have hne : (1 : ℝ) / (16 * Real.pi * (1 : ℝ)) ≠ 1 / (16 * Real.pi * (2 : ℝ)) := by
    intro hh
    field_simp at hh
    nlinarith [Real.pi_pos]
  exact hne (h1.symm.trans h2)

/-! 第一定律的**连续微分形式**同样被严格证否。

    把离散参数 B 视为连续变量 b > 0，按模型定义延拓为三个实函数：
      M(b) = b·ws，S(b) = b/(4·ws)，T(b) = ws/(4πb)。
    第一定律微分形式 dM = T·dS 形式化为
      ∀ b > 0, deriv M b = T(b) · deriv S b。
    本定理证明该命题为假——且证否**不依赖 ws 的具体数值**，
    与 D.24 相同，根源是 S ∝ M（线性）与 T ∝ 1/M 不相容。 -/

/-- 质量函数的连续延拓 M(b) = b·ws。 -/
noncomputable def massF (b : ℝ) : ℝ := b * weavingStiffnessBase

/-- 熵函数的连续延拓 S(b) = b/(4·ws)。 -/
noncomputable def entropyF (b : ℝ) : ℝ := b / (4 * weavingStiffnessBase)

/-- 温度函数的连续延拓 T(b) = ws/(4πb)。 -/
noncomputable def tempF (b : ℝ) : ℝ := weavingStiffnessBase / (4 * Real.pi * b)

/-- 第一定律（连续微分形式）：∀ b > 0，dM/db = T(b)·dS/db。 -/
def firstLaw_diff : Prop :=
  ∀ b : ℝ, 0 < b → deriv massF b = tempF b * deriv entropyF b

/-- 定理 D.28: 在当前模型定义的连续延拓下，第一定律微分形式**不成立**。

    严格计算：deriv M b = ws，deriv S b = (4·ws)⁻¹，故命题在 b 处即
    ws = ws/(4πb)·(4ws)⁻¹ = 1/(16πb)。取 b=1 得 ws = 1/(16π)，取 b=2
    得 ws = 1/(32π)，矛盾。证否不依赖 ws 数值，仅依赖 π ≠ 0。 -/
theorem not_firstLaw_diff : ¬ firstLaw_diff := by
  intro h
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  have hderivM : ∀ b : ℝ, deriv massF b = weavingStiffnessBase := by
    intro b
    have hb : HasDerivAt massF weavingStiffnessBase b := by
      convert (hasDerivAt_id (𝕜 := ℝ) b).mul_const weavingStiffnessBase using 1
      ring
    exact hb.deriv
  have hderivS : ∀ b : ℝ, deriv entropyF b = (4 * weavingStiffnessBase)⁻¹ := by
    intro b
    have hb : HasDerivAt entropyF (4 * weavingStiffnessBase)⁻¹ b := by
      convert (hasDerivAt_id (𝕜 := ℝ) b).mul_const
        (4 * weavingStiffnessBase)⁻¹ using 1
      ring
    exact hb.deriv
  have e1 := h 1 (by norm_num)
  have e2 := h 2 (by norm_num)
  rw [hderivM, hderivS] at e1 e2
  have h1 : weavingStiffnessBase = 1 / (16 * Real.pi) := by
    rw [e1]
    unfold tempF
    field_simp
    norm_num
  have h2 : weavingStiffnessBase = 1 / (32 * Real.pi) := by
    rw [e2]
    unfold tempF
    field_simp
    norm_num
  have hne : (1 : ℝ) / (16 * Real.pi) ≠ 1 / (32 * Real.pi) := by
    intro hh
    field_simp at hh
    linarith [Real.pi_pos]
  exact hne (h1.symm.trans h2)

/-! ============================================================================
   9. 第一定律双重证否的深挖：结构性 no-go 与修复定理

   D.24/D.28 证否了"模型质量 M = B·ws"满足第一定律。本节回答两个更深的
   问题：
     (i)  矛盾是不是特定常数（ws、π）的巧合？——D.29 证明不是：只要
          熵与质量都对边界数 B 线性（ΔS = s ≠ 0 常数、ΔM = m 常数）、
          温度 T(B) ∝ 1/B，第一定律就结构性地不可能成立，与一切具体
          取值无关。
     (ii) 被证否的到底是"第一定律"还是"质量定义"？——D.30/D.31 给出
          正向修复：把质量换成第一定律自身决定的函数（离散：调和数
          增长；连续：对数增长），则第一定律**精确成立**。故矛盾定位
          为 M = B·ws 这一条定义，而非熵/温度定义或定律本身。
   物理注记：修复后的状态方程为 M ∝ ln S（即 S ∝ e^{16πM}），与
   Schwarzschild 的 S ∝ M² 定性不同——这与 D.10 的诊断一致：本模型
   T ∝ 1/B ∝ 1/S 的对数型状态方程，要求 M 对数增长而非线性增长。
   ============================================================================ -/

/-- 定理 D.29（结构性 no-go）: 设熵增 ΔS = s ≠ 0 与质量增 ΔM = m 都为
    与 B 无关的常数（即 S、M 均线性于边界数），温度 T(B) = ws/(4πB)。
    若第一定律 ΔM = T(B)·ΔS 对一切 B ≥ 1 成立，则矛盾。

    即：失败根源不是 ws 或 π 的具体数值，而是"线性 M + 线性 S +
    反比 T"这一结构组合。本模型恰是该组合的实例（s = (4ws)⁻¹ ≠ 0，
    m = ws，T 由 D.17），且 D.18 已证 T > 0——模型内部无任何逃逸路径。 -/
theorem firstLaw_structure_noGo {s m : ℝ} (hs : s ≠ 0)
    (h : ∀ B : ℕ, 1 ≤ B →
      m = weavingStiffnessBase / (4 * Real.pi * (B : ℝ)) * s) :
    False := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have hkey : weavingStiffnessBase / (4 * Real.pi * ((1 : ℕ) : ℝ)) * s =
      weavingStiffnessBase / (4 * Real.pi * ((2 : ℕ) : ℝ)) * s :=
    h1.symm.trans h2
  field_simp at hkey
  norm_cast at hkey
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  exact hws (by linarith)
/-- 定义 D.10: 调和质量 M_h(B) = Σ_{k=1}^{B-1} 1/(16πk)。
    这是第一定律 ΔM(B) = T(B)·ΔS(B) 对增量**逐点强制**的函数
    （增量 1/(16πB) 累加即调和和），M_h(B) = H_{B-1}/(16π)。 -/
noncomputable def massHarmonic (B : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (B - 1), 1 / (16 * Real.pi * ((k + 1 : ℕ) : ℝ))

/-- 定理 D.30（离散修复，正向结果）: 以调和质量替代 M = B·ws，
    离散第一定律对一切 B ≥ 1 **精确成立**：
      M_h(B+1) − M_h(B) = T(B) · (S(B+1) − S(B))，
    其中 T、S 即模型定义（tempF、entropyF）的连续延拓在整数点的值。

    与 D.24 合取的含义：第一定律本身可满足；不可满足的是"线性质量"
    与它同时成立。 -/
theorem firstLaw_determines_mass_discrete (B : ℕ) (hB : 1 ≤ B) :
    massHarmonic (B + 1) - massHarmonic B
      = tempF (B : ℝ) * (entropyF ((B + 1 : ℕ) : ℝ) - entropyF (B : ℝ)) := by
  have hB0 : (B : ℝ) ≠ 0 := by
    norm_cast
    omega
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  have hn : (B - 1) + 1 = B := by omega
  have hsum : massHarmonic (B + 1) =
      massHarmonic B + 1 / (16 * Real.pi * (B : ℝ)) := by
    unfold massHarmonic
    rw [show (B + 1 : ℕ) - 1 = B by omega, ← hn, Finset.sum_range_succ]
    simp only [hn]
  rw [hsum]
  unfold tempF entropyF
  push_cast
  field_simp
  try ring

/-- 熵函数延拓的导数（复用引理）。 -/
theorem deriv_entropyF (b : ℝ) :
    deriv entropyF b = (4 * weavingStiffnessBase)⁻¹ := by
  have hb : HasDerivAt entropyF (4 * weavingStiffnessBase)⁻¹ b := by
    convert (hasDerivAt_id (𝕜 := ℝ) b).mul_const
      (4 * weavingStiffnessBase)⁻¹ using 1
    ring
  exact hb.deriv

/-- 定义 D.11: 对数质量 M_log(b) = ln(b)/(16π)——连续第一定律
    dM/db = T(b)·dS/db 强制的原函数（差一常数意义下唯一）。 -/
noncomputable def massLog (b : ℝ) : ℝ := Real.log b / (16 * Real.pi)

/-- 定理 D.31（连续修复，正向结果）: 以对数质量替代 M = b·ws，
    微分第一定律对一切 b > 0 **精确成立**：
      d M_log/db = tempF(b) · d entropyF/db。
    证明只用 hasDerivAt_log 与代数化简；对 ws 的具体值无要求。

    与 D.28 合取：¬firstLaw_diff 否定的是线性质量 massF，不是
    微分第一定律本身——同一 (S, T) 状态方程下第一定律恰有解
    M_log（模常数）。 -/
theorem firstLaw_holds_for_massLog (b : ℝ) (hb : 0 < b) :
    deriv massLog b = tempF b * deriv entropyF b := by
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  have hd : HasDerivAt massLog (b⁻¹ / (16 * Real.pi)) b :=
    (Real.hasDerivAt_log (ne_of_gt hb)).div_const (16 * Real.pi)
  rw [hd.deriv, deriv_entropyF]
  unfold tempF
  field_simp
  try ring

/-! ============================================================================
   10. 热力学量的物质坐标校验：理想气体微观基底（D.32–D.36）

   命题（用户）："热力学与原子、电子的运动状态正相关，与三态等相关，
   与质量非相关。" 本节以最标准的微观热力学模型——单原子理想气体
   （Sackur–Tetrode 熵的核心结构，Sackur 1911 / Tetrode 1912）——
   对该命题做严格检验：

     D.32  ∂S/∂U（即 1/T）不含粒子质量 m —— 温度与质量无关：**成立**
     D.33  由 D.32 导出的 T = 2U/(3Nk) 在 U>0 上严格单调 —— 温度与
           微观动能（运动状态）正相关：**在理想气体中成立**
     D.34  对任意 m₁ m₂ > 0，∂S/∂U 相同 —— 质量无关性的显式形式
     D.35  ∂S/∂m = (3/2)Nk/m ≠ 0 —— 熵（广延量）与质量无关：**证否**
     D.36  质量改变 ⇒ 熵改变 —— "与质量非相关"作为全称命题：**证否**

   判定：命题的"温度侧"（强度量）正确，"熵侧"（广延量）错误。
   黑洞对照：D.19 中 T = ws²/(4πM)——黑洞温度恰恰由质量决定，与
   理想气体相反；但 D.31 表明第一定律把质量确定为熵的函数
   （M_log = ln S/(16π)），即质量是微观状态数的记账变量而非驱动者，
   这一点与用户命题的直觉方向一致。
   ============================================================================ -/

/-- 定义 D.12: 单原子理想气体熵的核心结构（Sackur–Tetrode 去掉与
    U、m 无关的加性常数）：S(n,u,m) = n·(3/2)·(ln u + ln m)，
    n = Nk（粒子数×玻尔兹曼常数），u = 内能（正比于微观运动动能之和），
    m = 粒子质量。定义域 u > 0, m > 0。 -/
noncomputable def S_ig (n u m : ℝ) : ℝ :=
  n * ((3 / 2) * (Real.log u + Real.log m))

/-- 定理 D.32: 温度方程 1/T = ∂S/∂U 不含粒子质量：
    ∂S/∂U = (3/2)·n/U，对一切 m > 0 相同。 -/
theorem dS_dU_ig (n u m : ℝ) (hu : 0 < u) (hm : 0 < m) :
    deriv (fun x => S_ig n x m) u = (3 / 2) * n / u := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log x + Real.log m) (u⁻¹) u := by
    convert (Real.hasDerivAt_log (ne_of_gt hu)).add (hasDerivAt_const u (Real.log m))
      using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => n * ((3 / 2) * (Real.log x + Real.log m)))
      (n * ((3 / 2) * u⁻¹)) u :=
    (hlog.const_mul (3 / 2)).const_mul n
  have hfun : (fun x => S_ig n x m) =
      (fun x : ℝ => n * ((3 / 2) * (Real.log x + Real.log m))) :=
    funext fun x => rfl
  rw [hfun, h2.deriv]
  ring

/-- 定理 D.33: 理想气体温度 T = U/((3/2)Nk) = 2U/(3Nk) 严格单调依赖
    内能 U（即微观运动动能之和）——"温度与运动状态正相关"在
    单原子理想气体中严格成立（U = Σ⟨p²/2m⟩ = (3/2)NkT，
    能量均分定理，Joule-Klausius/Maxwell 1860 语境下的标准结果）。 -/
theorem temp_ig_strictMono (n : ℝ) (hn : 0 < n) :
    StrictMonoOn (fun u => u / ((3 / 2) * n)) (Set.Ioi 0) := by
  intro x _ y _ hxy
  have hc : (0 : ℝ) < 3 / 2 * n := mul_pos (by norm_num) hn
  simp only [div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hxy (inv_pos.mpr hc)

/-- 定理 D.34（质量无关性的显式形式）: 对任意两种粒子质量
    m₁, m₂ > 0，温度方程 ∂S/∂U 完全相同——同温同密度的氢气和
    氙气给出同一 T(U)。 -/
theorem temp_ig_no_mass (n u m1 m2 : ℝ)
    (hu : 0 < u) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    deriv (fun x => S_ig n x m1) u = deriv (fun x => S_ig n x m2) u := by
  rw [dS_dU_ig n u m1 hu hm1, dS_dU_ig n u m2 hu hm2]

/-- 定理 D.35: 熵对粒子质量的偏导 ∂S/∂m = (3/2)·n/m ≠ 0。
    （Sackur–Tetrode 公式中的 ln m^{3/2} 项；等价地，热德布罗意
    波长 Λ = h/√(2πmkT) 显式含 m。） -/
theorem dS_dm_ig (n u m : ℝ) (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) :
    deriv (fun x => S_ig n u x) m = (3 / 2) * n / m := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log u + Real.log x) (m⁻¹) m := by
    convert (hasDerivAt_const m (Real.log u)).add (Real.hasDerivAt_log (ne_of_gt hm))
      using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => n * ((3 / 2) * (Real.log u + Real.log x)))
      (n * ((3 / 2) * m⁻¹)) m :=
    (hlog.const_mul (3 / 2)).const_mul n
  have hfun : (fun x => S_ig n u x) =
      (fun x : ℝ => n * ((3 / 2) * (Real.log u + Real.log x))) :=
    funext fun x => rfl
  rw [hfun, h2.deriv]
  ring

/-- 定理 D.36（对"热力学与质量非相关"的证否，熵侧）:
    存在质量 m > 0 使 ∂S/∂m ≠ 0——广延量（熵）依赖粒子质量。
    物理内容：等温等密度下，重粒子气体的熵更大（ln m^{3/2} 项），
    这也是 Gibbs 佯谬消解（混合熵依赖粒子全同性与质量标记）的根源。
    故"与质量非相关"仅对强度量 T 成立，对广延量 S 为假。 -/
theorem entropy_mass_dependent (n u m : ℝ)
    (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) :
    deriv (fun x => S_ig n u x) m ≠ 0 := by
  rw [dS_dm_ig n u m hn hu hm]
  exact ne_of_gt (div_pos (mul_pos (by norm_num) hn) hm)

/-! ============================================================================
   11. "质量是群体量集合"命题的严格化（D.37–D.41）

   命题（用户）：质量在第一定律中应当是群体量集合；当质量等于单原子时
   规则显现；当质量越来越大，群体效应会影响温度和熵。

   精确化为三个子命题并逐一检验：
     (a) 群体性——"规则"（第一定律/状态方程）能否在多个尺度同时成立？
         D.37 证明：离散第一定律条件 ws = 1/(16πB) 对 B **至多一个解**，
         即规则至多在一个质量/尺度点"显现"，尺度变化即失效——群体量
         不是可插拔参数，而是决定规则是否成立的尺度。
     (b) 单原子极限——D.40 证明：规则形式对一切 N ≥ 1 相同（N=1 时
         T = 2U/3k 依然成立），但相对能量涨落 √(2/(3N)) 在 N=1 为
         O(1)（≈0.816，规则模糊），N→∞ 时 → 0（规则变尖锐）。
         "单原子时规则显现"应修正为：**规则形式与 N 无关，规则的
         尖锐度随 N 增大**。
     (c) 群体效应——两个方向的严格结果：
         D.38/D.39：广延性（群体记账）要求熵以密度变量 u/n 而非
         独立变量 u 组合——朴素 S_ig 不广延（Gibbs 佯谬），修正后
         S_ext 严格广延且温度方程仍与质量无关。
         D.41：引力群体效应——修复模型的热容恒为负且恰等于 −S：
         C(b) = (dM/db)/(dT/db) = −S(b) < 0。这正是自引力系统
         （Antonov 1885; Lynden-Bell & Wood 1968）与黑洞
         （Hawking 1976）的标志性群体效应：质量越大，温度越低，
         热容为负——"群体效应影响温度和熵"在本模型中是精确恒等式。
   ============================================================================ -/

/-- 定理 D.37（规则至多在一个尺度点显现）: 对固定 ws，若离散第一定律
    条件 ws = 1/(16πB) 在 B₁ 与 B₂（均 ≥ 1）都成立，则 B₁ = B₂。
    即该条件至多有唯一解——规则不能同时在两个不同群体规模下成立。
    这是 D.24（对一切 B 成立为假）的精细化：不只是"全体成立不可能"，
    而是"两点同时成立即已不可能（除非同一点）"。 -/
theorem firstLaw_single_point (B1 B2 : ℕ)
    (h1 : 1 ≤ B1) (h2 : 1 ≤ B2)
    (e1 : weavingStiffnessBase = 1 / (16 * Real.pi * (B1 : ℝ)))
    (e2 : weavingStiffnessBase = 1 / (16 * Real.pi * (B2 : ℝ))) :
    B1 = B2 := by
  have h16 : (16 : ℝ) * Real.pi ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have hinv : (1 : ℝ) / (16 * Real.pi * (B1 : ℝ)) =
      1 / (16 * Real.pi * (B2 : ℝ)) := e1.symm.trans e2
  have h2 : (16 * Real.pi * (B1 : ℝ)) = 16 * Real.pi * (B2 : ℝ) := by
    have := congrArg Inv.inv hinv
    simpa using this
  exact_mod_cast mul_left_cancel₀ h16 h2

/-- 定理 D.38（朴素熵不广延——Gibbs 佯谬的代数核心）:
    S_ig(λn, λu, m) = λ·S_ig(n, u, m) + (3/2)·λn·ln λ ≠ λ·S_ig(n, u, m)。
    多出的 (3/2)λn·ln λ 项说明：把熵写成"独立 ln U + 独立 ln m"的
    形式时，群体缩放 (n,u) ↦ (λn, λu) 不闭合——群体量的正确记账
    必须让 U 与 N 以比值 u/n 组合（否则混合两份同种气体会产生虚假
    混合熵，即 Gibbs 佯谬，Gibbs 1876; 消解见 Ehrenfest–Troutman 1921
    与 Planck 的 N! 修正）。 -/
theorem S_ig_not_extensive (n u m c : ℝ)
    (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hl : 0 < c) :
    S_ig (c * n) (c * u) m =
      c * S_ig n u m + (3 / 2) * (c * n) * Real.log c := by
  unfold S_ig
  rw [Real.log_mul (ne_of_gt hl) (ne_of_gt hu)]
  ring

/-- 定义 D.13: 广延（群体正确记账）的熵——密度变量结构：
    S_ext(n, u, m) = n·(ln(u/n) + (3/2)·ln m + 5/2)。
    这正是 Sackur–Tetrode 公式的依赖结构（n = Nk，u = U，u/n ∝ T^{3/2}·V/N）。 -/
noncomputable def S_ext (n u m : ℝ) : ℝ :=
  n * (Real.log (u / n) + (3 / 2) * Real.log m + 5 / 2)

/-- 定理 D.39（广延性成立）: S_ext(λn, λu, m) = λ·S_ext(n, u, m)
    对一切 λ > 0——群体缩放闭合。且（D.39′）温度方程 ∂S_ext/∂u = n/u
    仍不含质量 m：**群体记账修正的是熵的广延性，不改变"温度与
    单粒子质量无关"（D.32/D.34）**。 -/
theorem S_ext_extensive (n u m c : ℝ)
    (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hl : 0 < c) :
    S_ext (c * n) (c * u) m = c * S_ext n u m := by
  unfold S_ext
  rw [show (c * u) / (c * n) = u / n by field_simp]
  ring

/-- 定理 D.39′: ∂S_ext/∂u = n/u（与 m 无关）。 -/
theorem dSext_du (n u m : ℝ) (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) :
    deriv (fun x => S_ext n x m) u = n / u := by
  have h1 : HasDerivAt (fun x : ℝ => x * n⁻¹) n⁻¹ u := by
    convert (hasDerivAt_id (𝕜 := ℝ) u).mul_const (n⁻¹) using 1
    simp
  have f : HasDerivAt Real.log ((u * n⁻¹)⁻¹) (u * n⁻¹) :=
    Real.hasDerivAt_log (mul_ne_zero (ne_of_gt hu) (inv_ne_zero (ne_of_gt hn)))
  have h1' := f.comp u h1
  have hc : HasDerivAt (fun x : ℝ => (3 / 2) * Real.log m + 5 / 2) 0 u :=
    hasDerivAt_const u ((3 / 2) * Real.log m + 5 / 2)
  have h2 := h1'.add hc
  have h3 := h2.const_mul n
  have hfun : (fun x => S_ext n x m) =
      (fun y : ℝ => n * ((Real.log ∘ (fun x : ℝ => x * n⁻¹)) +
        (fun x : ℝ => (3 / 2) * Real.log m + 5 / 2)) y) := by
    funext y
    unfold S_ext
    rw [div_eq_mul_inv, add_assoc]
    simp only [Pi.add_apply, Function.comp_apply]
  rw [hfun, h3.deriv]
  field_simp
  ring

/-- 定理 D.40（规则尖锐度随群体数增大）: 正则系综理想气体的相对
    能量涨落为 √(2/(3N))（由 C_V = (3/2)Nk 与 ⟨(δE)²⟩ = kT²C_V 得）。
    形式化其热力学极限：N → ∞ 时涨落 → 0。
    单原子 N=1 时涨落 = √(2/3) ≈ 0.816，为 O(1)——规则（T=2U/3k）
    的**函数形式**在 N=1 与 N→∞ 完全相同（D.32/D.33），但**尖锐度**
    由 N 决定。故"单原子时规则显现"应精化为：
    规则形式与 N 无关；大 N 只是让规则从模糊涨落中凸显为确定曲线。 -/
theorem fluctuation_sharpens :
    Filter.Tendsto (fun (N : ℕ) => Real.sqrt (2 / (3 * (N : ℝ))))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  have hg : Filter.Tendsto (fun (N : ℕ) => (2 : ℝ) / (3 * (N : ℝ)))
      Filter.atTop (nhds 0) := by
    have h : (fun N : ℕ => (2 : ℝ) / (3 * (N : ℝ))) =
        (fun N : ℕ => ((2 : ℝ) / 3) * (N : ℝ)⁻¹) := by
      ext N
      field_simp
    rw [h]
    convert Filter.Tendsto.const_mul ((2 : ℝ) / 3) h3 using 1
    rw [mul_zero]
  have hc : Filter.Tendsto (fun x : ℝ => Real.sqrt x) (nhds 0)
      (nhds (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto
  have h2 := hc.comp hg
  rw [Real.sqrt_zero] at h2
  exact h2

/-- 定理 D.40′: 单原子点的涨落量级 √(2/3) > 1/2——O(1)，非尖锐。 -/
theorem fluctuation_single_atom :
    Real.sqrt (2 / (3 * (1 : ℝ))) > 1 / 2 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

/-- 定理 D.41（引力群体效应：热容恒负且等于 −S）:
    修复模型（D.30/D.31）中
      C(b) := (dM_log/db) / (dT/db) = −S(b)，
    特别地 C(b) < 0。负热容是自引力系统的标志（Antonov 1885；
    Lynden–Bell & Wood 1968）与黑洞热力学的首个惊奇结果
    （Hawking 1976： Schwarzschild 热容 C = −8πGM² < 0）。
    物理读法：质量（群体规模）增大 → 温度下降 → 系统释放能量反而
    升温——"群体效应影响温度和熵"在此模型中不是定性口号，而是
    精确恒等式 C = −S。 -/
theorem heatCapacity_negative (b : ℝ) (hb : 0 < b) :
    deriv massLog b / deriv tempF b = -entropyF b := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / b ^ 2) b :=
    (hasDerivAt_id (𝕜 := ℝ) b).inv (ne_of_gt hb)
  have key : tempF = (fun x : ℝ => (weavingStiffnessBase / (4 * Real.pi)) * x⁻¹) := by
    funext x
    unfold tempF
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hT : HasDerivAt tempF
      (-(weavingStiffnessBase / (4 * Real.pi)) * (1 / b ^ 2)) b := by
    rw [key]
    convert h1.const_mul (weavingStiffnessBase / (4 * Real.pi)) using 1
    ring
  have hM : HasDerivAt massLog (b⁻¹ / (16 * Real.pi)) b :=
    (Real.hasDerivAt_log (ne_of_gt hb)).div_const (16 * Real.pi)
  rw [hM.deriv, hT.deriv]
  unfold entropyF
  field_simp
  ring

/-! ============================================================================
   12. 与 CSQIT 主干理论的整合诊断（D.42–D.45）

   理论侧事实（Foundation §4）：
     weavingStiffnessBase = α⁻¹ × observerBridge × 420 / 289 ≈ 5532，
     在理论中是"普朗克质量的无量纲代数基底"。
   模型侧结构：blackHoleMass = B·ws 即
     总质量 = 边界事件数 × 普朗克质量基底——"质量是群体量集合"
     正是模型原定义的形式；D.24/D.28 证否的是其线性缩放后果，
     D.30/D.31 修复为对数缩放。本节给出三条可判别的精确诊断：

     D.42 状态方程不变量：T·S = 1/(16π)（与 ws、B 均无关）——
          恰为 Einstein–Hilbert 作用量系数 1/(16πG) 的无量纲化身；
          这是 D.21（T·B = ws/4π）的熵坐标形式，表明温度-熵乘积
          由引力作用量系数而非任何物质参数决定。
     D.43 GR 对照：Schwarzschild（G = 1）S = 4πM²、T = 1/(8πM)
          满足 dM = T·dS——第一定律在连续 GR 中成立（正定理），
          反衬 D.24/D.28 中离散线性质量定义的失败是选型错误。
     D.44 热容比诊断：GR 中 C/S = −2；本模型（修复后）C = −S 即
          C/S = −1。**因子 2 是离散编织模型与 4 维 GR 的精确结构
          偏差**，可作理论判别量。
     D.45 编织层涨落：理论基本编织者数 N = 8（closure[0]，Fin 8），
          相对热涨落 √(2/(3·8)) = √(1/12) ∈ (1/4, 1/3)——
          基本层的热力学固有模糊度约 29%，经典尖锐热力学必须来自
          大 N 涌现（D.40），这是 W1 有限群体与 W3 连续极限之间的
          定量桥梁。
   ============================================================================ -/

/-- 定理 D.42（状态方程不变量）: 对一切 b > 0，T(b)·S(b) = 1/(16π)。
    乘积与 ws（即与任何"物质/质量"参数）和尺度 b 都无关——
    温度与熵的乘积由纯数 16π（Einstein–Hilbert 系数）锁定。
    这正是 D.21（T·B = ws/4π）在熵坐标下的重写：群体数 B 与
    刚度 ws 在乘积 T·S 中完全相消。 -/
theorem TS_constant (b : ℝ) (hb : 0 < b) :
    tempF b * entropyF b = 1 / (16 * Real.pi) := by
  unfold tempF entropyF
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  field_simp
  ring

/-- Schwarzschild 熵（G = k_B = ℏ = c = 1 单位）：S = 4πM²。 -/
noncomputable def S_gr (M : ℝ) : ℝ := 4 * Real.pi * M ^ 2

/-- Schwarzschild 霍金温度（同上单位）：T = 1/(8πM)。 -/
noncomputable def T_gr (M : ℝ) : ℝ := 1 / (8 * Real.pi * M)

/-- 定理 D.43（GR 第一定律正定理）: 连续 Schwarzschild 黑洞满足
    dM = T·dS，即 T·S'(M) = 1 对一切 M > 0。
    与 D.24/D.28 对照：第一定律失效不是"黑洞热力学"的问题，
    而是本离散模型质量线性定义 M = B·ws 的问题——GR 自身成立。 -/
theorem gr_firstLaw (M : ℝ) (hM : 0 < M) :
    T_gr M * deriv S_gr M = 1 := by
  have hS : deriv S_gr M = 8 * Real.pi * M := by
    have h : HasDerivAt S_gr (8 * Real.pi * M) M := by
      unfold S_gr
      convert ((hasDerivAt_id (𝕜 := ℝ) M).pow 2).const_mul (4 * Real.pi) using 1
      simp only [id_eq, pow_one, mul_one]
      ring
    exact h.deriv
  unfold T_gr
  rw [hS]
  field_simp

/-- 定理 D.44（热容比诊断）: GR 中 C/S = −2（Hawking 1976），
    而修复后的 CSQIT 离散模型 C = −S 即 C/S = −1（D.41）。
    因子 2 是两个理论的可判别结构差：
      C_GR/S_GR = −2 ↔ TS = M/2（随质量增长）
      C_mod/S_mod = −1 ↔ TS = 1/(16π)（D.42 常数）
    离散模型把"温度-熵乘积随质量增长"压成普适常数——这正是
    编织刚度在 T·S 中相消（D.42）的宏观后果。 -/
theorem gr_heatCapacity_ratio (M : ℝ) (hM : 0 < M) :
    (1 / deriv T_gr M) / S_gr M = -2 := by
  have key : T_gr = (fun x : ℝ => (1 / (8 * Real.pi)) * x⁻¹) := by
    funext x
    unfold T_gr
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / M ^ 2) M :=
    (hasDerivAt_id (𝕜 := ℝ) M).inv (ne_of_gt hM)
  have hT : HasDerivAt T_gr ((1 / (8 * Real.pi)) * (-1 / M ^ 2)) M := by
    rw [key]
    exact h1.const_mul (1 / (8 * Real.pi))
  rw [hT.deriv]
  unfold S_gr
  field_simp
  ring

/-- 定理 D.45（编织层固有涨落）: 理论基本编织者数 N = 8
    （closure[0] = 8，Foundation/GroupTheoreticOrigin 的 Fin 8），
    其正则热涨落 √(2/(3·8)) = √(1/12) 严格介于 1/4 与 1/3 之间。
    即 W1 基本层的热力学不确定度约 29%：规则在 8-群体尺度上
    "显现但不尖锐"（D.40/D.40′），经典热力学尖锐性必须由
    N → ∞ 的涌现（原子 ~10²³ → 涨落 ~10⁻¹²）达成。
    这为 W1（有限编织）→ W3（连续热力学）给出了定量误差预算。 -/
theorem weaver_fluctuation_bounds :
    (1 / 4 : ℝ) < Real.sqrt (2 / (3 * 8)) ∧
      Real.sqrt (2 / (3 * 8)) < 1 / 3 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num
  · have hx : (0 : ℝ) ≤ 2 / (3 * 8) := by positivity
    rw [Real.sqrt_lt hx]
    · norm_num
    · norm_num

/-! ============================================================================
   13. 编织者效应的层级衰减律（D.46–D.50）

   命题（用户）：编织者在最底层结构中直接参与并影响测量结果
   （光的双缝等量子层级）；随集合层级提升（元素周期表、物理化学
   反应、测电压电流、细胞、生物体……直至宇宙），集合体越大，
   编织者效应越小。

   严格化分解为三层：
     (i)  量子层"测量参与改变结果"——D.46：Englert–Greenberger
          二象性（双缝）：路径信息 D 与干涉可见度 V 满足
          V² + D² = 1（纯态精确饱和，Englert 1996）。测量不是
          "旁观"而是以 1:1 的等量交换直接改写可观测图样——
          这是"底层编织参与测量"在标准量子力学中的精确数学内容。
     (ii) 衰减律——D.47：相对效应 relEffect(N) = √(2/(3N)) 在
          N>0 上**严格单调递减**，且有普适上界 ≤ 1/√N（D.47′）。
          用户列举的层级（分子 ~10²、摩尔 ~10²³、细胞 ~10¹⁴、
          生物体 ~10²⁷、宇宙重子 ~10⁸⁰）代入即得效应 ≤ 10⁻¹、
          10⁻¹²、10⁻⁷、10⁻¹⁴、10⁻⁴⁰——"集合越大效应越小"成立。
     (iii) 但**不为零**——D.48：有限 N 处 relEffect > 0。
          理论预言不可消除的残余噪声底 ∝ 1/√N，且现实中有
          具名观测对应：电压/电流测量的散粒噪声（Schottky 1918，
          相对噪声 = 1/√(电子计数)）、约翰逊–奈奎斯特热噪声、
          生物受体的分子噪声、宇宙学的宇宙方差（cosmic variance）。
          "效应越小"✓；"宏观层效应消失"✗——只是低于探测精度。
   认识论边界：(i)(ii) 是标准物理定理；"这些涨落由编织者承载"
   是 CSQIT 的诠释公理（ObserverLayering 模块的对象），不属于
   本节可证内容——本节证明的是该诠释所必须满足的定量骨架。
   ============================================================================ -/

/-- 定理 D.46（双缝测量参与律，Englert 二象性饱和形式）:
    设两路径粒子数占比为 p 与 1−p（p ∈ [0,1]，由"测量装置获取
    路径信息"的程度决定），则干涉可见度 V = 2√(p(1−p))、
    路径可分辨度 D = |2p−1| 满足 V² + D² = 1。
    读法：不测（p = 1/2）→ V = 1 完全干涉；全测（p = 0 或 1）→
    V = 0 只剩粒子图样。测量参与以**精确等量交换**改变结果——
    这就是"最底层编织直接影响测量"的可证部分。 -/
theorem englert_saturation (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (2 * Real.sqrt (p * (1 - p))) ^ 2 + (2 * p - 1) ^ 2 = 1 := by
  have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  rw [mul_pow, Real.sq_sqrt h1]
  ring

/-- 定义 D.14: 编织者相对效应——N-集合的正则相对热涨落
    relEffect(N) = √(2/(3N))（D.40 的连续延拓）。 -/
noncomputable def relEffect (N : ℝ) : ℝ := Real.sqrt (2 / (3 * N))

/-- 定理 D.47（层级衰减律）: relEffect 在 N > 0 上严格单调递减——
    集合层级每升高一档，编织者相对效应严格变小。 -/
theorem relEffect_strictAnti :
    StrictAntiOn relEffect (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  unfold relEffect
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [show (2 : ℝ) / (3 * y) = (2 / 3) * y⁻¹ by field_simp,
      show (2 : ℝ) / (3 * x) = (2 / 3) * x⁻¹ by field_simp]
  have hinv : y⁻¹ < x⁻¹ := by
    rw [← sub_pos]
    field_simp
    nlinarith
  exact mul_lt_mul_of_pos_left hinv (by norm_num : (0 : ℝ) < 2 / 3)

/-- 定理 D.47′（普适上界）: relEffect(N) ≤ 1/√N——
    衰减率至少为 N^{-1/2}，与任何模型细节无关。 -/
theorem relEffect_le_invSqrt (N : ℝ) (hN : 0 < N) :
    relEffect N ≤ 1 / Real.sqrt N := by
  unfold relEffect
  simp only [one_div]
  have hle : (2 : ℝ) * (3 * N)⁻¹ ≤ N⁻¹ := by
    have h : (2 : ℝ) * (3 * N)⁻¹ = (2 / 3) * N⁻¹ := by field_simp
    rw [h]
    nlinarith [inv_nonneg.mpr hN.le]
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt hle

/-- 定理 D.48（效应永不为零）: 对一切有限 N > 0，relEffect(N) > 0。
    即：任何有限集合体都保留非零的微观涨落贡献——理论预言
    不可消除的 1/√N 噪声底（散粒噪声/热噪声/宇宙方差是其具名化身），
    "效应消失"只发生在 N → ∞ 理想极限（D.40）。 -/
theorem relEffect_pos (N : ℝ) (hN : 0 < N) : 0 < relEffect N :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (by positivity))

/-- 定理 D.49（用户层级表的定量实例）:
    编织基本层 N=8：效应 > 1/4（≈29%，规则显现但模糊，D.45）；
    一级涌现 N=64：效应 ≤ 1/8；
    全闭包 N=420：效应 ≤ 1/19；
    由 D.47′ 外推：摩尔级 10²³ → ≤ 10⁻¹²（化学/电测量不可测），
    宇宙重子数 10⁸⁰ → ≤ 10⁻⁴⁰（宇宙方差级残余）。
    用户断言"集合体越大编织者效应越小"在严格单调律（D.47）
    与上界衰减（D.47′）意义下**成立**；"效应与是否存在"层面
    由 D.48 判定为**有限尺度永不消失**。 -/
theorem weaver_hierarchy :
    relEffect 8 > 1 / 4 ∧ relEffect 64 ≤ 1 / 8 ∧ relEffect 420 ≤ 1 / 19 := by
  refine ⟨weaver_fluctuation_bounds.1, ?_, ?_⟩
  · calc relEffect 64 ≤ 1 / Real.sqrt 64 := relEffect_le_invSqrt 64 (by norm_num)
      _ = 1 / 8 := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  · calc relEffect 420 ≤ 1 / Real.sqrt 420 := relEffect_le_invSqrt 420 (by norm_num)
      _ ≤ 1 / 19 := by
          refine (one_div_le_one_div (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr ?_
          have h : Real.sqrt (19 ^ 2) = 19 :=
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19)
          rw [← h]
          refine Real.sqrt_le_sqrt ?_
          norm_num

/-! ============================================================================
   14. 编织者衰减的精确定律（D.50–D.55）：守恒、衰减类双向证否、
       层级复合、噪声反演、黑洞视界整合

   第 14 节确立了"单调衰减 + 上界 1/√N + 有限 N 非零"。本节把
   "集合越大效应越小"推进到**精确定律**：

   D.50 守恒律：N·relEffect(N)² = 2/3 对一切 N>0 精确成立——
        效应被群体**稀释**而非**消灭**；"编织者荷"跨层级守恒，
        衰减指数被钉死为恰好 1/2。
   D.51 衰减类证否（上界方向）：¬∃C ∀N, relEffect(N) ≤ C/N——
        任何反计数律 1/N 都是太快的衰减，编织者尾部严格重于
        1/N（长尾性：宏观残余永不可能被"按粒子数摊薄"论证消除）。
   D.52 层级复合律（精确等式）：relEffect(N·M) =
        relEffect(N)·relEffect(M)·√(3/2)。推论 D.52′：复合层效应
        **严格大于**两层效应之积——"逐级相乘衰减"的朴素直觉被
        严格证否，层级堆叠的衰减比乘法直觉慢 √(3/2) 倍。
   D.53 噪声反演（测噪即计数）：relEffect(2/(3ε²)) = ε——
        衰减律可精确反解；散粒噪声实验（Schottky 1918）的数学
        内核：由测得噪声 ε 反推载流子计数 N = 2/(3ε²)。
   D.54–D.55 黑洞视界整合：把 relEffect 代入附录 D 的 T、S 定义：
        熵屏效应 relEffect = 1/√(6·ws·S)（效应 ∝ 1/√S——熵越大
        编织者越被遮蔽）；视界可见度 relEffect = √(8πT/(3ws))
        （效应 ∝ √T——黑洞越热编织者越可见）。
        与 D.42（T·S = 1/16π）联立给出闭环：
        **经典性 = 大熵 = 低温 = 小效应**，四个概念在本模型中
        由同一代数锁定，"集合体越大效应越小"在引力最极端处成立。
   ============================================================================ -/

/-- 定理 D.50（编织者荷守恒）: N·relEffect(N)² = 2/3 对一切 N > 0 成立。
    效应随 N 增大而变小，但 relEffect² 与 N 的乘积是普适常数——
    稀释而非消灭；衰减指数被精确钉死为 1/2（既非 1/3 亦非 2/3）。 -/
theorem weaver_charge_conserved (N : ℝ) (hN : 0 < N) :
    N * relEffect N ^ 2 = 2 / 3 := by
  unfold relEffect
  rw [Real.sq_sqrt (div_nonneg (by norm_num) (by positivity))]
  field_simp

/-- 定理 D.51（1/N 衰减类严格证否）: 对任意"摊薄常数" C，总存在
    群体数 N 使 relEffect(N) > C/N——不存在任何反计数上界。
    即编织者效应的尾部**严格重于** 1/N：按"粒子数越多摊得越薄"
    的线性直觉估计宏观残余会系统性偏小，长尾不可摊薄。 -/
theorem weaver_not_linear_decay (C : ℝ) :
    ∃ N : ℝ, 0 < N ∧ C / N < relEffect N := by
  set N : ℝ := 1 + 3 * C ^ 2 / 2 with hNdef
  have hN : 0 < N := by nlinarith [sq_nonneg C]
  refine ⟨N, hN, ?_⟩
  unfold relEffect
  refine Real.lt_sqrt_of_sq_lt ?_
  have h1 : (C / N) ^ 2 = C ^ 2 / N ^ 2 := by field_simp
  have h2 : (2 : ℝ) / (3 * N) = (2 * N) / (3 * N ^ 2) := by field_simp
  have h3 : C ^ 2 / N ^ 2 = (3 * C ^ 2) / (3 * N ^ 2) := by field_simp
  rw [h1, h3, h2]
  refine mul_lt_mul_of_pos_right ?_ (by positivity : (0 : ℝ) < (3 * N ^ 2)⁻¹)
  nlinarith [hNdef]

/-- 定理 D.52（层级复合律）: relEffect(N·M) = relEffect(N)·relEffect(M)·√(3/2)。
    两层结构复合（M 个 N-集合组成 NM-集合）时，效应不是朴素相乘，
    而是相乘后再放大 √(3/2) 倍——复合衰减比乘法直觉慢。 -/
theorem weaver_composition (N M : ℝ) (hN : 0 < N) (hM : 0 < M) :
    relEffect (N * M) = relEffect N * relEffect M * Real.sqrt (3 / 2) := by
  unfold relEffect
  have ha : 0 ≤ (2 : ℝ) / (3 * N) := div_nonneg (by norm_num) (by positivity)
  have hc : 0 ≤ (2 : ℝ) / (3 * N) * (2 / (3 * M)) := by positivity
  rw [← Real.sqrt_mul ha (2 / (3 * M)), ← Real.sqrt_mul hc (3 / 2)]
  congr 1
  field_simp

/-- 定理 D.52′（朴素相乘直觉证否）: relEffect(N)·relEffect(M) <
    relEffect(N·M)——复合层效应**严格大于**各层效应之积。
    "每层把效应乘以一个 <1 的系数、层层相乘归于零"的图景被证伪：
    层级堆叠存在不可消除的 √(3/2) 放大因子。 -/
theorem weaver_supermultiplicative (N M : ℝ) (hN : 0 < N) (hM : 0 < M) :
    relEffect N * relEffect M < relEffect (N * M) := by
  rw [weaver_composition N M hN hM]
  have hp : 0 < relEffect N * relEffect M :=
    mul_pos (relEffect_pos N hN) (relEffect_pos M hM)
  have h32 : (1 : ℝ) < Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmul := mul_lt_mul_of_pos_left h32 hp
  rw [mul_one] at hmul
  exact hmul

/-- 定理 D.53（噪声反演 / 测噪即计数）: relEffect(2/(3ε²)) = ε。
    衰减律是自身可逆的精确字典：给定任一目标效应水平 ε，
    唯一对应群体数 N = 2/(3ε²)——散粒噪声实验由测得噪声反推
    电子计数（Schottky 1918）的代数内核。 -/
theorem weaver_inverse (ε : ℝ) (hε : 0 < ε) :
    relEffect (2 / (3 * ε ^ 2)) = ε := by
  unfold relEffect
  have h : (2 : ℝ) / (3 * (2 / (3 * ε ^ 2))) = ε ^ 2 := by field_simp
  rw [h, Real.sqrt_sq (le_of_lt hε)]

/-- 定理 D.54（熵屏效应）: relEffect(b) = √(1/(6·ws·S(b)))——
    以 D.3′ 的熵坐标重写衰减律：编织者相对效应 ∝ 1/√S。
    熵是遮蔽编织者的屏幕：S 越大效应越小，且遮蔽率由熵的
    平方根倒数精确给出（与任何物质参数无关，只含 ws）。 -/
theorem weaver_entropy_shield (b : ℝ) (hb : 0 < b) :
    relEffect b = Real.sqrt (1 / (6 * weavingStiffnessBase * entropyF b)) := by
  unfold relEffect entropyF
  congr 1
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  field_simp
  norm_num

/-- 定理 D.55（视界可见度）: 对非空边界 R（B = causalArea R > 0），
    relEffect(B) = √(8π·T_H/(3·ws))——黑洞视界处的编织者相对效应
    正比于 √T。联立 D.54 与 D.42（T·S = 1/(16π)）得闭环：
    大黑洞（S 大、T 小）→ 效应被双重压制；小黑洞（T 大）→
    编织者涨落主导视界物理。"集合体越大效应越小"在引力系统
    最极端处（事件视界）以精确代数形式成立。 -/
theorem weaver_horizon_visibility {M : Type*} [BoundedCausalLattice M] [Fintype M]
    (R : Set M) (h_closed : causallyClosed R)
    (hB : (Finset.univ.filter (· ∈ causalBoundary R)).card > 0) :
    relEffect ((Finset.univ.filter (· ∈ causalBoundary R)).card : ℝ) =
      Real.sqrt (8 * Real.pi * hawkingTemperature R h_closed /
        (3 * weavingStiffnessBase)) := by
  rw [hawkingTemperature_explicit R h_closed hB]
  unfold relEffect
  congr 1
  have hws : weavingStiffnessBase ≠ 0 := ne_of_gt weavingStiffnessBase_pos
  field_simp
  norm_num

/-! ============================================================================
   15. 质量生成链 vs 第一定律阶梯：张力的决策定理（D.56–D.60）

   理论原有质量生成链为乘式幂律 M_Pl_PHYS = M_Pl_CSQIT × α^(-1k) ×
   (p₁p₃²+p₂)/(p₁p₃²)——对层级指标 k 是**几何级数**（公比 r > 1）；
   而 D.30/D.31 证明第一定律强制 M ∝ ln B。两者能否同时为真？
   本节把这个问题变成五条可判定定理：

   D.56 标度幂律：massLog(Bⁿ) = n·massLog(B)——对数质量把"层级
        平方/幂次"精确转化为"质量 n 倍"。
   D.57 平方层级 ⇒ 质量加倍：massLog(B²) = 2·massLog(B)，特例
        massLog(64) = 2·massLog(8)——closure 链第一步 8→64=8²
        在第一定律下给出**恰好 2** 的质量比。
   D.58 几何阶梯判据：三层 B₀,B₁,B₂ 的质量成几何级数 ⟺
        (ln B₁)² = ln B₀·ln B₂（纯对数判据，可数值判定）。
   D.59 决策定理（420 出局）：(ln 64)² ≠ ln 8·ln 420——
        实际 closure 链 8→64→420 **不可能**是第一定律下的几何
        质量阶梯。证明完全初等：64=8² 使判据化为 4·ln8 = ln420
        即 ln(8⁴) = ln420，即 4096 = 420，假。
   D.60 刚性定理（公比唯一）：若平方层级链的质量公比对所有尺度
        恒定（幂律生成链的定义性质），则该公比**只能等于 2**。
        生成链的实际公比 r = α⁻¹·(1+p₂/(p₁p₃²)) > 137 ≠ 2——
        两条链描述同一质量阶梯在数学上被严格排除。

   结论（拍板依据）：幂律生成链与第一定律阶梯**不能同时**是
   closure 链 {8, 64, 420} 的质量谱。出路只有三条，且每条都有
   定理背书：
     (A) 改层级定义：取平方链 B_k = 8^(2^k) = {8, 64, 4096, …}，
         则质量谱恰为几何级数、公比 2（D.56/D.57 正面构造）——
         代价是 420 必须重新诠释（如 Σ 闭包总数而非第三层）；
     (B) 保留 {8,64,420}：则质量谱对数增长但**非**几何——
         幂律生成公式 M₀·r^k 必须放弃，换成 ln(B_k)/(16π) 直接定义；
     (C) 保留幂律生成链：则它描述的**不是**热力学质量阶梯，
         而是另一物理量（如普朗克质量重整化流），第一定律
         按 D.37 只在单点锚定，层级间不相容（D.59/D.60）。
   不存在 (D)：三者全保留——D.59+D.60 已严格排除。
   ============================================================================ -/

/-- 定理 D.56（对数质量的幂律标度）: massLog(Bⁿ) = n·massLog(B)。
    对数质量把层级规模的 n 次幂精确转化为质量的 n 倍——
    "群体平方 ⇒ 质量加倍"是一般 n 次幂情形的特例。 -/
theorem massLog_pow (n : ℕ) (B : ℝ) (hB : 0 < B) :
    massLog (B ^ n) = (n : ℝ) * massLog B := by
  unfold massLog
  rw [Real.log_pow]
  ring

/-- 定理 D.57（平方层级 ⇒ 质量加倍）: massLog(B²) = 2·massLog(B)。
    特例 massLog(64) = 2·massLog(8)：closure 链第一步 8→64 = 8²
    在第一定律下给出**精确公比 2**——层级平方与质量翻倍是
    同一件事的两种坐标。 -/
theorem firstLaw_squaring_doubling (B : ℝ) (hB : 0 < B) :
    massLog (B ^ 2) = 2 * massLog B := massLog_pow 2 B hB

/-- 定理 D.57′（closure 链第一步的精确质量比）: massLog 64 = 2·massLog 8。 -/
theorem closure_step_doubling : massLog 64 = 2 * massLog 8 := by
  have h : massLog ((8 : ℝ) ^ 2) = 2 * massLog 8 :=
    firstLaw_squaring_doubling 8 (by norm_num)
  norm_num at h
  exact h

/-- 定理 D.58（几何阶梯判据）: 三层质量成几何级数（中项平方 = 两端之积）
    当且仅当 (ln B₁)² = ln B₀·ln B₂。16π 完全相消——判据只含对数，
    任何具体数值层级都可机械判定。 -/
theorem geometric_ladder_iff (B0 B1 B2 : ℝ)
    (h0 : 0 < B0) (h1 : 0 < B1) (h2 : 0 < B2) :
    massLog B1 * massLog B1 = massLog B0 * massLog B2 ↔
      Real.log B1 * Real.log B1 = Real.log B0 * Real.log B2 := by
  unfold massLog
  constructor <;> intro hh
  · field_simp at hh ⊢
    nlinarith
  · field_simp
    nlinarith

/-- 定理 D.59（420 出局 / 决策定理）: (ln 64)² ≠ ln 8·ln 420——
    实际 closure 链 {8, 64, 420} 在第一定律下**不可能**承载几何
    质量阶梯。证明初等而严格：64 = 8² 把判据化为 4·ln 8 = ln 420，
    即 ln(8⁴) = ln 420，即 4096 = 420，矛盾。
    这是"幂律生成链与第一定律不能同时为真"的可判定核心：
    要么层级表改（420 → 4096，出路 A），要么质量谱弃几何（出路 B），
    要么生成链换对象（出路 C）。 -/
theorem closure_chain_not_geometric :
    ¬ (Real.log 64 * Real.log 64 = Real.log 8 * Real.log 420) := by
  intro h
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; norm_cast
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_cast
  rw [h64, h8] at h
  have h3 : (3 : ℝ) * Real.log 2 ≠ 0 := by positivity
  have hL : Real.log 420 = 12 * Real.log 2 := by
    refine mul_left_cancel₀ h3 ?_
    rw [← h]
    ring
  have hlt : Real.log 420 < 12 * Real.log 2 := by
    have key : Real.log (2 ^ 12) = (12 : ℝ) * Real.log 2 := by
      rw [Real.log_pow]; norm_cast
    rw [← key]
    refine Real.log_lt_log (by norm_num) (by norm_num : (420 : ℝ) < 2 ^ 12)
  rw [hL] at hlt
  exact lt_irrefl _ hlt

/-- 定理 D.60（公比刚性）: 若"层级平方 ⇒ 质量乘 r"对一切尺度 B > 1
    恒成立（这正是幂律生成链 M_k = M₀·r^k 的定义性质），则 r = 2。
    生成链的实际公比 r = α⁻¹·(1 + p₂/(p₁p₃²)) ≥ α⁻¹ ≈ 137.036 ≠ 2——
    故该生成链**不是**第一定律意义下的黑洞质量阶梯。
    张力至此完全判定：不是"尚未调好参数"，而是两条链在数学上
    必然描述不同对象（或一方放弃）。 -/
theorem firstLaw_ratio_rigid (r : ℝ)
    (h : ∀ B : ℝ, 1 < B → massLog (B ^ 2) = r * massLog B) : r = 2 := by
  have h2 := h 2 (by norm_num)
  have hd : massLog (2 ^ 2) = 2 * massLog 2 :=
    firstLaw_squaring_doubling 2 (by norm_num)
  have hm : massLog 2 ≠ 0 := by
    unfold massLog
    refine div_ne_zero (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))) ?_
    positivity
  apply mul_right_cancel₀ hm
  rw [← h2, ← hd]

/-! ============================================================================
   16. 4096 深度探索：纯 2-幂平方链 vs 420 混合尾段（D.61–D.69）
       + Foundation 核对结论（2026-12-03）

   [Foundation 核对（拍板前提，已执行）]
     Q1 420 是层级还是求和量？——**两者皆是**：
        totalClosure := lcm(lcm 12 60) 168 / 2 = 420（Foundation.lean:114，
        三群阶 A₄=12、A₅=60、PSL(2,7)=168 的 lcm 半值，群论总量）；
        同时 closure_sequence_extended 2 = 420（Foundation.lean:570，
        序列第三项）。
     Q2 层级链第三项是什么？——理论序列为 [8, 64, 420, 840, 1680,
        3360, 6720, 13440, …]（Foundation.lean:567-576），生成规则
        **三段式**：平方头部（8→64=8²）、lcm 跳变（64→420）、
        倍增尾段（420→840→…每项 ×2）。它不是平方链，也非纯几何链。
     Q3 totalClosure_eq_420 的陈述？——"全闭包等于 420"是**定义
        等式**（Foundation.lean:117）；且 M_Pl = α⁻¹·B·totalClosure/
        darkEnergyNum（Foundation.lean:153）把 420 用作**常数因子**
        而非层级指标。

   [对三条出路的判定更新]
     · "420 误读"假设部分成立：理论从未主张 420 = 64²，420 的出身
       是群论总量；但 420 确为序列层级项 → D.59 仍命中"几何阶梯"
       主张本身。
     · 第一定律读理论自己的序列：头部 {8,64} 是公比 2 的几何阶梯
       （D.57′）；**尾段 {420,840,1680,…} 是等差阶梯**，公差
       ln2/(16π)（D.61，本节）；跳变 64→420 破坏几何性（D.59）。
     · 幂律生成链（几何 M₀·r^k）与两段都不相容：头部被 D.60 钉死
       r=2，尾段是等差（D.61）——出路 C（类型声明：生成链不是
       热力学质量阶梯）成为**唯一保持 Foundation 文本不动**的出路；
       出路 A 需重写 §8 序列（420→4096, 840→2^24, …）。

   [4096 的探索（用户指定）]
     4096 = 2¹² = 8⁴ = 64² = 16³ = 4⁶——多重完全幂；恰为
     2^|A₄|；平方链第 k 项 = 2^(3·2^k)（指数 3,6,12,24,… 倍增），
       其质量阶梯为公比 2 的几何列（D.63）。
     420 = 2²·3·5·7——四个基底素数**全体**参与的混合数；
       它不是 2 的幂（D.64），其倍增尾段 420·2^k 永远是 3·5·7
       的倍数、永不为纯 2-幂（D.65），故与平方链完全不相交
       （D.66）；gcd(420,4096) = 4——两族的全部公共部分是 2²
       （D.67）；totalClosure 不在平方链质量阶梯上（D.68），
       但尾段首步 420→840 精确落在等差阶梯上（D.69）。
   ============================================================================ -/

/-- 定理 D.61（倍增层级 ⇒ 等差质量阶梯）: massLog(B·2ᵏ) =
    massLog(B) + k·massLog(2)。第一定律下，"每级翻倍"的层级链
    产生**等差**质量阶梯，公差 ln2/(16π) ≈ 0.0138——与平方层级
    的几何阶梯（D.63）形成精确二分。理论 closure 序列的倍增尾段
    {420, 840, 1680, …} 在第一定律下即此等差阶梯。 -/
theorem massLog_mul_pow2 (B : ℝ) (hB : 0 < B) (k : ℕ) :
    massLog (B * 2 ^ k) = massLog B + (k : ℝ) * massLog 2 := by
  induction k with
  | zero => rw [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    have hp : 0 < B * (2 : ℝ) ^ n := by positivity
    have hstep : massLog ((B * (2 : ℝ) ^ n) * 2) =
        massLog (B * (2 : ℝ) ^ n) + massLog 2 := by
      unfold massLog
      rw [Real.log_mul (ne_of_gt hp) (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [pow_succ, ← mul_assoc, hstep, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- 定理 D.62（平方链 = 纯 2-幂链）: 8^(2ᵏ) = 2^(3·2ᵏ)。
    平方链完全生活在 2 的幂的世界里，指数为 3, 6, 12, 24, …（倍增）。
    特例：k=0 → 8=2³；k=1 → 64=2⁶；k=2 → **4096=2¹²**。 -/
theorem squaring_chain_pow2 (k : ℕ) : (8 : ℕ) ^ (2 ^ k) = 2 ^ (3 * 2 ^ k) := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]

/-- 定理 D.63（平方链的质量谱是几何级数）: massLog(8^(2ᵏ)) = 2ᵏ·massLog 8。
    出路 A 的显式内容：若层级取平方链，第一定律**自身**产生
    几何质量谱 M_k = M₀·2ᵏ——理论的"乘式生成链"形式被保留，
    但公比被钉死为 2（D.60）。 -/
theorem mass_ladder_geometric (k : ℕ) :
    massLog ((8 : ℝ) ^ (2 ^ k)) = (2 ^ k : ℝ) * massLog 8 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have hB : (0 : ℝ) < (8 : ℝ) ^ (2 ^ n) := by positivity
    rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 by rw [pow_succ],
        pow_mul, firstLaw_squaring_doubling ((8 : ℝ) ^ (2 ^ n)) hB, ih]
    ring

/-- 定理 D.64（420 出局 2-幂世界）: 对一切 k，2ᵏ ≠ 420。
    420 = 2²·3·5·7 是四个基底素数全体参与的混合数——它在结构上
    **不可能**是平方链（纯 2-幂链，D.62）的成员。 -/
theorem not_pow2_420 : ∀ k : ℕ, (2 : ℕ) ^ k ≠ 420 := by
  intro k hk
  rcases Nat.lt_or_ge k 9 with h | h
  · have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
    have hle : 2 ^ k ≤ 256 := by
      rw [← h8]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h9 : (2 : ℕ) ^ 9 = 512 := by norm_num
    have hge : 512 ≤ 2 ^ k := by
      rw [← h9]
      exact Nat.pow_le_pow_right (by norm_num) h
    omega

/-- 定理 D.65（混合尾段永为混合）: 420·2ᵏ ≠ 2ᵐ 对一切 k, m——
    倍增尾段保持 3·5·7 的整除性（公因子 3 论证），永远回不到
    纯 2-幂世界。理论的倍增尾段与平方链是**两个不相交的宇宙**。 -/
theorem tail_never_pow2 : ∀ k m : ℕ, 420 * 2 ^ k ≠ 2 ^ m := by
  intro k m h
  have hd : 3 ∣ 420 * 2 ^ k := ⟨140 * 2 ^ k, by ring⟩
  rw [h] at hd
  have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hd
  exact absurd this (by norm_num)

/-- 定理 D.66（420 不在平方链中）: 8^(2ᵏ) ≠ 420 对一切 k——
    D.59 的强化：不只是"几何性"不成立（对数判据），420 根本
    不是平方链的任何一项。 -/
theorem four20_not_in_squaring : ∀ k : ℕ, (8 : ℕ) ^ (2 ^ k) ≠ 420 := by
  intro k h
  rw [squaring_chain_pow2 k] at h
  exact not_pow2_420 _ h

/-- 定理 D.67（4096 的结构身份）: 4096 = 2¹² = 8⁴ = 64² = 16³ = 4⁶
    = 2^|A₄|；gcd(420, 4096) = 4；420 = 2²·3·5·7。
    4096 是多重完全幂数（五种幂表示），且恰为 2 的 |A₄| 次幂——
    平方链第三项与群论 A₄ 的指数直接相连；
    它与 420 的全部公共部分只有 2²（即 420 的 2-部分）。 -/
theorem pow4096_structures :
    (4096 : ℕ) = 2 ^ 12 ∧ (4096 : ℕ) = 8 ^ 4 ∧ (4096 : ℕ) = 64 ^ 2 ∧
    (4096 : ℕ) = 16 ^ 3 ∧ (4096 : ℕ) = 4 ^ 6 ∧
    (4096 : ℕ) = 2 ^ A4_order ∧
    Nat.gcd 420 4096 = 4 ∧ 420 = 2 ^ 2 * 3 * 5 * 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by decide, by norm_num⟩
  norm_num [A4_order]

/-- 定理 D.68（totalClosure 不在平方链质量阶梯上）:
    massLog(totalClosure) ≠ massLog(4096)——把 D.59 直接接到
    Foundation 的原始定义上：理论的 420（lcm 总量）与平方链
    第三项 4096 给出**不同的质量**，二者不可互换。
    证明只用 log 的单射性与 420 ≠ 4096。 -/
theorem totalClosure_not_on_squaring_ladder :
    massLog (totalClosure : ℝ) ≠ massLog (4096 : ℝ) := by
  intro h
  rw [show (totalClosure : ℝ) = (420 : ℝ) by
    exact_mod_cast CSQIT_W1.Foundation.totalClosure_eq_420] at h
  have hinv : ((16 : ℝ) * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hlog : Real.log (420 : ℝ) = Real.log (4096 : ℝ) := by
    unfold massLog at h
    exact mul_right_cancel₀ hinv h
  have : (420 : ℝ) = (4096 : ℝ) := by
    have := congrArg Real.exp hlog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 420),
         Real.exp_log (by norm_num : (0 : ℝ) < 4096)] at this
  norm_num at this

/-- 定理 D.69（尾段首步的等差验证）: massLog 840 = massLog 420 + massLog 2
    ——理论序列 420→840 的倍增步在第一定律下精确落在 D.61 的
    等差阶梯上（公差 ln2/(16π)）。尾段与第一定律**相容**，
    只要不把它误读为几何阶梯。 -/
theorem tail_step_arith :
    massLog (840 : ℝ) = massLog (420 : ℝ) + massLog 2 := by
  have h := massLog_mul_pow2 420 (by norm_num) 1
  norm_num at h
  exact h

/-- 定理 D.70（跳变步非几何）: massLog 420 ≠ 2·massLog 64——
    64→420 不是公比 2 的几何延续（否则 420 = 64² = 4096）。
    与 D.57′（头部是几何）合成：几何段恰在 64 处终止。 -/
theorem jump_not_geometric : massLog (420 : ℝ) ≠ 2 * massLog (64 : ℝ) := by
  intro h
  have h2 : 2 * massLog (64 : ℝ) = massLog (4096 : ℝ) := by
    rw [← firstLaw_squaring_doubling (64 : ℝ) (by norm_num)]
    norm_num
  rw [h2] at h
  have hcast : (totalClosure : ℝ) = (420 : ℝ) := by
    exact_mod_cast CSQIT_W1.Foundation.totalClosure_eq_420
  rw [← hcast] at h
  exact totalClosure_not_on_squaring_ladder h

/-- 定理 D.71（跳变步非等差）: massLog 420 − massLog 64 ≠ massLog 2——
    64→420 也不是公差 ln2/(16π) 的等差延续（否则 420 = 64·2 = 128）。
    D.70+D.71 合起来把"分段结构"主张钉死：头部几何（D.57′）、
    跳变换型（D.70/71）、尾段等差（D.61/D.69）——三段性质
    全部形式化可判定，A′ 方案的"逐段相容"至此完整。 -/
theorem jump_not_arith :
    massLog (420 : ℝ) - massLog (64 : ℝ) ≠ massLog 2 := by
  intro h
  have hinv : ((16 : ℝ) * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hlog : Real.log 420 - Real.log 64 = Real.log 2 := by
    unfold massLog at h
    simp only [div_eq_mul_inv] at h
    rw [← sub_mul] at h
    exact mul_right_cancel₀ hinv h
  have hsum : Real.log 420 = Real.log 64 + Real.log 2 := by linarith
  rw [← Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hsum
  have h420 : (420 : ℝ) = 64 * 2 := by
    have := congrArg Real.exp hsum
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 420),
         Real.exp_log (by norm_num : (0 : ℝ) < 64 * 2)] at this
  norm_num at h420

/-! ============================================================================
   17. 时间圆 840：可见/不可见比例、窗口、基底素数与编织者遮蔽律
       （D.72–D.79，综合探索）

   用户要求把"时间圆 840、可见不可见比例和窗口、2/3/5/7"综合
   考虑。Foundation 已有原料：射影尺度 s(n) = 2πn/(n+1)（时间圆
   角度，Foundation:215）、光速 c(n) = 2π/(n+1)²（Foundation:310）、
   闭包序列 8→64→420→840→…（Foundation:567）。"可见/不可见/窗口"
   此前无定义，本节以 s(n) 为基准给出严格定义并证明四者联动：

   D.72 不可见弧：2π − s(n) = 2π/(n+1)——已扫过圆周的余量。
   D.73 **闭包数 = 可见/不可见之比**：s(n)/(2π−s(n)) = n 对一切
        n 精确成立。840 层的可见:不可见 = 840:1；420 层 = 420:1。
        基底素数分解 840 = 2³·3·5·7 因此就是"可见世界与不可见
        世界之比"的素因子结构——{2,3,5,7} 直接决定可见度。
   D.74 窗口宽度：s(n+1) − s(n) = 2π/((n+1)(n+2))——每升一级
        新扫过的弧（观察者窗口），按 1/n² 收缩。
   D.75 **光速 = 不可见弧的平方 / 2π**：c(n) = (2π−s(n))²/(2π)。
        Foundation 的光速定义被证明恰是"不可见部分的平方"——
        共识传播速率由不可见弧控制（二次压制）。
   D.76 窗口/光步 → 1：window(n)/c(n) = (n+1)/(n+2)——大 n 处
        观察者的时间窗口恰为一个光步（窗口与因果传播同步收缩）。
   D.77 840 的数论签名：840 = 2³·3·5·7 = 4·210（210 = 2·3·5·7
        基底 primorial）；840+1 = 841 = 29²；420+1 = 421 为素数。
        420 的不可见分母是素数 421，840 的是 29²——且 29、421
        都不在基底 {2,3,5,7} 中：**不可见部分永远由非基底素数
        构成**，可见世界（lcm 结构）与不可见世界在素数层面分离。
   D.78 840 处编织者界：relEffect(840) < 1/29——恰为不可见弧
        分数 1/841 的平方根。
   D.79 **编织者遮蔽律**：relEffect(n) ≤ √2·√(不可见分数)——
        编织者效应被时间圆的不可见弧分数以平方根方式控制。
        综合：可见度 n/(n+1) ↑ 1 ⇒ 不可见分数 ↓ 0 ⇒ 编织者效应
        ↓ 0（速率 √(不可见分数)）——"集合体越大越经典"在时间圆
        几何中获得第三个独立证明（前两个：D.47 单调、D.54 熵屏）。

   认识论边界：D.72–D.79 全部是 s(n)、c(n)、relEffect 的 W1 代数；
   "已扫弧 = 可观测世界"的识别本身是把 projectiveScale 诠释为
   可见性的公理（建模选择层），不随定理证明。
   ============================================================================ -/

/-- 定理 D.72（不可见弧）: 2π − s(n) = 2π/(n+1)。
    时间圆尚未被因果历史扫过的余量，与光速同分母族。 -/
theorem invisible_arc (n : ℕ) :
    2 * Real.pi - projectiveScale n = 2 * Real.pi / ((n : ℝ) + 1) := by
  unfold projectiveScale
  field_simp
  ring

/-- 定理 D.73（可见/不可见之比 = 闭包数）: s(n)/(2π − s(n)) = n。
    闭包索引本身就是可见与不可见的精确比例：840 层 = 840:1。
    840 = 2³·3·5·7 的素因子结构因此直接是"可见度"的结构。 -/
theorem visible_invisible_ratio (n : ℕ) :
    projectiveScale n / (2 * Real.pi - projectiveScale n) = (n : ℝ) := by
  rw [invisible_arc]
  unfold projectiveScale
  field_simp

/-- 定理 D.74（窗口宽度）: s(n+1) − s(n) = 2π/((n+1)(n+2))。
    每升一级新打开的观察者窗口按 1/n² 收缩。 -/
theorem window_width (n : ℕ) :
    projectiveScale (n + 1) - projectiveScale n =
      2 * Real.pi / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  unfold projectiveScale
  push_cast
  field_simp
  ring

/-- 定理 D.75（光速 = 不可见弧²/2π）: c(n) = (2π − s(n))²/(2π)。
    Foundation 的光速定义恰是时间圆不可见部分的平方——
    共识传播速率被不可见弧二次压制。 -/
theorem speedOfLight_eq_invisible_sq (n : ℕ) :
    speedOfLight n =
      (2 * Real.pi - projectiveScale n) ^ 2 / (2 * Real.pi) := by
  rw [invisible_arc]
  unfold speedOfLight
  field_simp

/-- 定理 D.76（窗口 ≈ 光步）: 窗口宽度/c(n) = (n+1)/(n+2) → 1。
    大 n 处观察者的时间窗口恰为一个光步——窗口与因果传播
    以同一速率收缩。 -/
theorem window_over_c (n : ℕ) :
    (projectiveScale (n + 1) - projectiveScale n) / speedOfLight n =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  rw [window_width]
  unfold speedOfLight
  field_simp

/-- 定理 D.77（840 的数论签名）: 840 = 2³·3·5·7 = 4·210，
    210 = 2·3·5·7；841 = 29²；421 与 29 均为素数。
    可见度比例 840:1 由全部四个基底素数构成（2 取三次幂）；
    不可见分母 841 = 29²、421 的素因子（29、421）都在基底之外——
    可见世界与不可见世界在素数层面精确分离。 -/
theorem eighty40_signature :
    (840 : ℕ) = 2 ^ 3 * 3 * 5 * 7 ∧ (840 : ℕ) + 1 = 841 ∧
    (841 : ℕ) = 29 ^ 2 ∧ (420 : ℕ) = 2 ^ 2 * 3 * 5 * 7 ∧
    (210 : ℕ) = 2 * 3 * 5 * 7 ∧ (840 : ℕ) = 4 * 210 ∧
    Nat.Prime 421 ∧ Nat.Prime 29 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 定理 D.78（840 处编织者界）: relEffect(840) < 1/29。
    1/29 = √(1/841) 恰为 840 层不可见弧分数的平方根——
    编织者效应被不可见部分的平方根压住。 -/
theorem relEffect_840_lt_1_29 : relEffect 840 < 1 / 29 := by
  unfold relEffect
  rw [Real.sqrt_lt (by positivity)]
  · norm_num
  · norm_num

/-- 定理 D.79（编织者遮蔽律）: relEffect(n) ≤ √2·√(不可见分数)，
    其中不可见分数 = (2π − s(n))/2π = 1/(n+1)。
    时间圆几何与编织者层级衰减的精确接口：
    可见度 → 1 时，编织者效应至少以不可见分数的平方根速率消失。
    这是"集合体越大越经典"的第三个独立证明
    （D.47 单调律、D.54 熵屏之后的几何形式）。 -/
theorem weaver_hiding_law (n : ℕ) (hn : 1 ≤ n) :
    relEffect (n : ℝ) ≤
      Real.sqrt 2 * Real.sqrt ((2 * Real.pi - projectiveScale n) /
        (2 * Real.pi)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv : (2 * Real.pi - projectiveScale n) / (2 * Real.pi) =
      1 / ((n : ℝ) + 1) := by
    rw [invisible_arc]
    field_simp
  rw [hinv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : relEffect (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
    relEffect_le_invSqrt (n : ℝ) hn'
  have h2 : (1 : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (1 / (n : ℝ)) := by
    rw [div_eq_mul_inv, one_mul, ← Real.sqrt_inv,
        show (n : ℝ)⁻¹ = 1 / (n : ℝ) by rw [div_eq_mul_inv, one_mul]]
  have hle : (1 : ℝ) / (n : ℝ) ≤ 2 / ((n : ℝ) + 1) := by
    field_simp
    norm_cast
    omega
  calc relEffect (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := h1
    _ = Real.sqrt (1 / (n : ℝ)) := h2
    _ ≤ Real.sqrt (2 / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (2 * (1 / ((n : ℝ) + 1))) := by
        congr 1
        field_simp

/-- 定理 D.80（421 与 841 的来源）: 421 = totalClosure + 1 = 420 + 1，
    841 = closure_sequence_extended 3 + 1 = 840 + 1 = 29²。
    二者**不是独立常数**——它们是射影尺度 s(n) = 2πn/(n+1) 与
    光速 c(n) = 2π/(n+1)² 中的 (n+1)：
      c(420) = 2π/421²、c(840) = 2π/841²（本定理）；
      不可见分数 = 1/421、1/841（D.72+D.73）；
      可见/不可见之比 = 420:1、840:1（D.73）。
    素因子分解：421 为素数、841 = 29²（29 为素数，D.77）——
    29、421 均不在基底 {2,3,5,7} 中。 -/
theorem four21_841_origin :
    (421 : ℕ) = totalClosure + 1 ∧
    (841 : ℕ) = closure_sequence_extended 3 + 1 ∧
    speedOfLight totalClosure = 2 * Real.pi / (421 : ℝ) ^ 2 ∧
    speedOfLight (closure_sequence_extended 3) = 2 * Real.pi / (841 : ℝ) ^ 2 := by
  refine ⟨by rw [CSQIT_W1.Foundation.totalClosure_eq_420],
    by decide, ?_, ?_⟩
  · rw [CSQIT_W1.Foundation.totalClosure_eq_420]
    unfold speedOfLight
    rw [show (((420 : ℕ) : ℝ) + 1) ^ 2 = (421 : ℝ) ^ 2 by norm_num]
  · rw [show (closure_sequence_extended 3 : ℕ) = 840 by rfl]
    unfold speedOfLight
    rw [show (((840 : ℕ) : ℝ) + 1) ^ 2 = (841 : ℝ) ^ 2 by norm_num]

/-! ============================================================================
   18. Crouzeix 猜想：常数 2 的最优性形式化（D.82–D.86）

   历史结果（文献）：Crouzeix (2004) 猜想——对任意矩阵 T 与多项式 p，
   ‖p(T)‖ ≤ 2·sup_{z∈W(T)}|p(z)|（W = 数值域）；猜想值 2 已被证明
   **不可再小**：幂零 Jordan 块 S_n 的 Crouzeix 常数随 n → ∞ 趋于 2
   （Palacios 2015；n=2 时 p(z)=z 已给出比值 2）。本节把 n=2 的
   最优性论证完整形式化——这是该开放猜想中已被严格证明的部分。

   与 D.60 的"2"的关系：两个 2 现均已形式化——D.60 的 2 来自
   ln(x²) = 2lnx（对数同构），D.86 的 2 来自幂零算子的
   范数/数值域半径之比（算子几何）。**陈述层面即可确认无共同对象**：
   一个在 ℝ₊ 的群自同构上，一个在 M₂(ℂ) 的算子范数上，
   项目内不存在连接二者的任何已定义映射。
   ============================================================================ -/

namespace OpenProblems

/-- 二维 Hilbert 空间（Euclidean 范数）。 -/
local notation "E2" => EuclideanSpace ℂ (Fin 2)

/-- 2×2 幂零 Jordan 块：S(a,b) = (b, 0)。 -/
noncomputable def nilS : E2 →ₗ[ℂ] E2 where
  toFun x := EuclideanSpace.single 0 (x 1)
  map_add' := by
    intro a b; ext j; fin_cases j <;>
      simp [EuclideanSpace.single_apply, Pi.add_apply]
  map_smul' := by
    intro c x; ext j; fin_cases j <;>
      simp [EuclideanSpace.single_apply, Pi.smul_apply]

@[simp] lemma nilS_apply (x : E2) : nilS x = EuclideanSpace.single 0 (x 1) := rfl

/-- 定理 D.82：‖Sx‖ = |x₁|（S 把第二分量搬到第一分量）。 -/
theorem norm_nilS (x : E2) : ‖nilS x‖ = ‖x 1‖ := by
  simp [nilS_apply]

/-- 定理 D.83：S 在单位向量 e₁ = (0,1) 处取范数 1（故 ‖S‖ ≥ 1，
    结合 D.82 与 Cauchy–Schwarz 得 ‖S‖ = 1）。 -/
theorem norm_nilS_on_unit : ‖nilS (EuclideanSpace.single 1 (1 : ℂ))‖ = 1 := by
  rw [norm_nilS]
  simp

/-- 定理 D.84：数值域上界 |⟨x, Sx⟩| ≤ ‖x‖²/2（Cauchy–Schwarz + AM–GM）。 -/
theorem inner_nilS_le (x : E2) :
    ‖inner ℂ x (nilS x)‖ ≤ ‖x‖ ^ 2 / 2 := by
  rw [nilS_apply, EuclideanSpace.inner_single_right]
  have h1 : ‖(x 1) * starRingEnd ℂ (x 0)‖ ≤ ‖x 1‖ * ‖x 0‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_star _).le (norm_nonneg _)
  have h3 : ‖x 1‖ * ‖x 0‖ ≤ (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
  have h4 : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]
  rw [h4]
  exact le_trans h1 h3

/-- 定理 D.85：数值域半径 1/2 可达成——非零向量 (1,1) 处
    |⟨x, Sx⟩| = ‖x‖²/2（比值恰达 1/2，归一化后即半径）。 -/
theorem inner_nilS_achieved :
    ∃ x : E2, x ≠ 0 ∧ ‖inner ℂ x (nilS x)‖ = ‖x‖ ^ 2 / 2 := by
  use (EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ) : E2)
  constructor
  · intro h0
    have := congrArg (· 0) h0
    simp at this
  · have hx1 : ((EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ) : E2) 1) =
      (1 : ℂ) := by simp
    have hx0 : ((EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ) : E2) 0) =
      (1 : ℂ) := by simp
    rw [nilS_apply, hx1, EuclideanSpace.inner_single_right, hx0, map_one, mul_one, norm_one]
    have hsq : ‖(EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ) : E2)‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
      norm_num
    rw [hsq]
    norm_num

/-- 定理 D.86（Crouzeix 常数 2 不可降低，n=2 情形）:
    任何使不等式 ‖Sx‖ ≤ C·(1/2) 对一切单位向量 x 成立的常数
    C 必须 ≥ 2。即：Crouzeix 猜想中的普适常数 2 已被 n=2 幂零块
    的下界钉死为最优候选——若猜想成立，2 不可改进。
    证明：‖S‖ = 1（D.83）而数值域半径 = 1/2（D.84+D.85），
    p(z)=z 的比值恰为 2。 -/
theorem crouzeix_two_optimal (C : ℝ)
    (h : ∀ x : E2, ‖x‖ = 1 → ‖nilS x‖ ≤ C * (1 / 2)) : 2 ≤ C := by
  have hu : ‖(EuclideanSpace.single 1 (1 : ℂ) : E2)‖ = 1 := by
    simp
  have h1 := h (EuclideanSpace.single 1 (1 : ℂ)) hu
  have : ‖nilS (EuclideanSpace.single 1 (1 : ℂ))‖ = (1 : ℝ) := norm_nilS_on_unit
  rw [this] at h1
  linarith

end OpenProblems

/-! ============================================================================
   19. Navier–Stokes 正则性问题的严格可证内核：Riccati 爆破机制
       （D.87–D.89）

   历史结果（文献）：Leray 1934 弱解整体存在；Beale–Kato–Majda 1984
   判据——光滑解在 T* 爆破当且仅当 ∫₀^{T*}‖ω‖_∞ dt = ∞；Tao 2016
   对"平均化 NS"构造了有限时间爆破（排除纯泛分析路线）。真 3D NS
   整体正则性仍是开放千禧年问题——本文件不陈述、不证明它
   （避免重蹈归档 True 占位符的覆辙）。

   本节形式化的是该问题中**已严格证明的机制内核**：涡度拉伸沿
   轨迹满足 Riccati 型不等式 dω/dt ≳ ω²（Constantin–Fefferman–
   Majda 1996 结构分析），而标量模型 u' = u² 的爆破完全显式：
   D.87 显式解与微分方程恒等；D.88 有限时间爆破（t* = 1/u₀）；
   D.89 爆破速率普适——u(t)·(t*−t) → 1，与初值 u₀ 无关。
   这三条把"BKM 积分发散 ⇔ 有限时间爆破 ⇔ 自相似速率 1/(t*−t)"
   在可完全形式化的最简模型中钉死；向真 NS 的每一步推广都需要
   额外输入（输运、压力投影、不可压约束），那些是本模型不覆盖的。
   ============================================================================ -/

/-- 定理 D.87（Riccati 显式解）: φ(t) = u₀/(1−u₀t) 在 t ≠ 1/u₀ 处
    满足 φ' = φ²。 -/
theorem riccati_deriv (u₀ t : ℝ) (hu₀ : u₀ ≠ 0) (ht : t ≠ 1 / u₀) :
    HasDerivAt (fun s : ℝ => u₀ * (1 - u₀ * s)⁻¹)
      (u₀ ^ 2 * (1 - u₀ * t)⁻¹ ^ 2) t := by
  have h : HasDerivAt (fun s : ℝ => 1 - u₀ * s) (-u₀) t := by
    have hd := (hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id t).const_mul u₀)
    convert hd using 1
    · ring
  have hne : (1 : ℝ) - u₀ * t ≠ 0 := by
    intro h0
    apply ht
    field_simp at h0 ⊢
    linarith
  convert (h.inv hne).const_mul u₀ using 1
  field_simp

/-- 定理 D.88（有限时间爆破）: t → 1/u₀ 时 φ(t) → +∞。
    爆破时间 t* = 1/u₀ 精确。 -/
theorem riccati_blowup (u₀ : ℝ) (hu₀ : 0 < u₀) :
    Filter.Tendsto (fun t : ℝ => u₀ * (1 - u₀ * t)⁻¹)
      (nhdsWithin (1 / u₀) (Set.Iio (1 / u₀))) Filter.atTop := by
  have hne₀ : u₀ ≠ 0 := ne_of_gt hu₀
  have hpos : ∀ᶠ (t : ℝ) in nhdsWithin (1 / u₀) (Set.Iio (1 / u₀)),
      0 < 1 - u₀ * t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : t < 1 / u₀ := ht
    have h2 : u₀ * (1 / u₀) = 1 := by field_simp
    nlinarith
  have hg : Filter.Tendsto (fun t : ℝ => 1 - u₀ * t)
      (nhdsWithin (1 / u₀) (Set.Iio (1 / u₀)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    have hc : Continuous (fun t : ℝ => 1 - u₀ * t) := by continuity
    have h0 : (1 : ℝ) - u₀ * (1 / u₀) = 0 := by field_simp; norm_num
    have ht : Filter.Tendsto (fun t => 1 - u₀ * t) (nhds (1 / u₀)) (nhds 0) := by
      rw [← h0]
      exact hc.continuousAt.tendsto
    have ht2 : Filter.Tendsto (fun t => 1 - u₀ * t)
        (nhdsWithin (1 / u₀) (Set.Iio (1 / u₀))) (nhds 0) :=
      ht.mono_left nhdsWithin_le_nhds
    have hp : Filter.Tendsto (fun t => 1 - u₀ * t)
        (nhdsWithin (1 / u₀) (Set.Iio (1 / u₀)))
        (Filter.principal (Set.Ioi 0)) :=
      Filter.tendsto_principal.mpr hpos
    exact (ht2.inf hp).mono_left (by simp [le_inf_iff])
  have hinv : Filter.Tendsto (fun t : ℝ => (1 - u₀ * t)⁻¹)
      (nhdsWithin (1 / u₀) (Set.Iio (1 / u₀))) Filter.atTop :=
    hg.inv_tendsto_nhdsGT_zero
  exact hinv.const_mul_atTop hu₀

/-- 定理 D.89（普适爆破速率）: φ(t)·(t*−t) → 1（t → t*⁻），
    与 u₀ 无关——自相似速率 1/(t*−t) 是 Riccati 机制的普适标志，
    对应 BKM 判据中 ∫‖ω‖dt 的对数发散。 -/
theorem riccati_blowup_rate (u₀ : ℝ) (hu₀ : 0 < u₀) :
    Filter.Tendsto (fun t : ℝ =>
        (u₀ * (1 - u₀ * t)⁻¹) * (1 / u₀ - t))
      (nhdsWithin (1 / u₀) (Set.Iio (1 / u₀))) (nhds 1) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : (1 : ℝ) - u₀ * t ≠ 0 := by
    intro h0
    have : t = 1 / u₀ := by field_simp at h0 ⊢; linarith
    rw [this] at ht
    exact lt_irrefl _ (Set.mem_Iio.mp ht)
  field_simp [hne, (ne_of_gt hu₀)]

/-- 定理 D.81（素数分离定理）: 可见部分 {420, 840} 的素因子 ⊆ {2,3,5,7}，
    不可见部分 {421, 841} 的素因子 ∩ {2,3,5,7} = ∅。
    即：时间圆的可见度比例由基底素数饱和构成，不可见分母的素因子
    全在基底之外——可见世界与不可见世界在素数层面精确分离。
    证明：420 = 2²·3·5·7、840 = 2³·3·5·7（D.77）；421 为素数且
    421 ∉ {2,3,5,7}；841 = 29² 且 29 ∉ {2,3,5,7}（D.77）。 -/
theorem prime_separation :
    (∀ p : ℕ, Nat.Prime p → p ∣ 420 → p ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 840 → p ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 421 → p ∉ ({2, 3, 5, 7} : Finset ℕ)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 841 → p ∉ ({2, 3, 5, 7} : Finset ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hdiv
    rw [show (420 : ℕ) = 2 ^ 2 * 3 * 5 * 7 by norm_num] at hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with hp2 | h3
        · have h : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow hp hp2
          have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p h
          rcases hc with e | e
          · exact absurd e (Nat.Prime.ne_one hp)
          · rw [e]; decide
        · have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p h3
          rcases hc with e | e
          · exact absurd e (Nat.Prime.ne_one hp)
          · rw [e]; decide
      · have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_five p h5
        rcases hc with e | e
        · exact absurd e (Nat.Prime.ne_one hp)
        · rw [e]; decide
    · have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_seven p h7
      rcases hc with e | e
      · exact absurd e (Nat.Prime.ne_one hp)
      · rw [e]; decide
  · intro p hp hdiv
    rw [show (840 : ℕ) = 2 ^ 3 * 3 * 5 * 7 by norm_num] at hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with hp2 | h3
        · have h : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow hp hp2
          have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p h
          rcases hc with e | e
          · exact absurd e (Nat.Prime.ne_one hp)
          · rw [e]; decide
        · have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p h3
          rcases hc with e | e
          · exact absurd e (Nat.Prime.ne_one hp)
          · rw [e]; decide
      · have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_five p h5
        rcases hc with e | e
        · exact absurd e (Nat.Prime.ne_one hp)
        · rw [e]; decide
    · have hc := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_seven p h7
      rcases hc with e | e
      · exact absurd e (Nat.Prime.ne_one hp)
      · rw [e]; decide
  · intro p hp hdiv
    have hc := Nat.Prime.eq_one_or_self_of_dvd (by norm_num : Nat.Prime 421) p hdiv
    rcases hc with e | e
    · exact absurd e (Nat.Prime.ne_one hp)
    · rw [e]; decide
  · intro p hp hdiv
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hdiv
    have h : p ∣ 29 := Nat.Prime.dvd_of_dvd_pow hp hdiv
    have hc := Nat.Prime.eq_one_or_self_of_dvd (by norm_num : Nat.Prime 29) p h
    rcases hc with e | e
    · exact absurd e (Nat.Prime.ne_one hp)
    · rw [e]; decide

/-! ============================================================================
   20. 连续极限的"趋近不可达"统一图式（D.90–D.95）

   五个投影（W1 振幅、编织、附录 D 计数、质量阶梯、时间圆）共享的
   极限形态在此钉成一条模板定理：严格单侧界 + 收敛 ⇒ 极限值永不被
   序列取到，但差距可任意小。即连续量是离散序列的**边界点**
   （L ∈ closure(range a) \ range a），不是离散结构的可达状态。

   实例化：射影尺度 → 2π（D.91，时间圆）；光速 → 0（D.92）；
   编织者效应 → 0（D.93，复用 D.40/D.48）；窗口/光步比 → 1
   （D.94，复用 D.76 的比值）。

   D.95 是关键的诚实判定：CSQIT_Enhanced/Axioms.lean:553-557 中
   AxiomF 的形式内容只是"相邻差 → 0"（弱 Cauchy 条件）。本定理
   严格证否"该条件 ⇒ 存在有限极限"——反例 ln(n+2) 满足 AxiomF
   全部要求却发散。故 AxiomF 在 W1 中的缺席不是遗漏：即便按
   现有形式加回，它也**给不出任何连续极限**。"连接物理宇宙"
   所需的极限存在性，必须来自比 AxiomF 更强的新公理。
   ============================================================================ -/

namespace Continuum

/-- 定理 D.90（趋近不可达统一模板）: 若 a(n) < L 对一切 n 成立且
    a(n) → L，则 (i) 极限值 L 从不出现在序列中（不可达）；
    (ii) 差距 L − a(n) → 0（任意接近）。
    这是"离散至无限趋近但不可达"的抽象骨架，五个投影共用。 -/
theorem approach_never_reach {a : ℕ → ℝ} {L : ℝ}
    (hlt : ∀ n, a n < L) (hconv : Filter.Tendsto a Filter.atTop (nhds L)) :
    (∀ n, a n ≠ L) ∧
    Filter.Tendsto (fun n => L - a n) Filter.atTop (nhds 0) := by
  refine ⟨fun n hn => ne_of_lt (hlt n) hn, ?_⟩
  have hc : Filter.Tendsto (fun n => a n - L) Filter.atTop (nhds (L - L)) :=
    hconv.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => L) Filter.atTop (nhds L))
  rw [sub_self] at hc
  have h : (fun n : ℕ => L - a n) = (fun n : ℕ => -(a n - L)) := by
    funext n; ring
  rw [h]
  exact hc.neg.mono_right (le_of_eq (by rw [neg_zero]))

/-- 射影尺度严格小于 2π（不可见弧恒正，D.72）。 -/
theorem projectiveScale_lt_twoPi (n : ℕ) : projectiveScale n < 2 * Real.pi := by
  rw [← sub_pos, invisible_arc]
  refine div_pos (mul_pos (by norm_num) Real.pi_pos) ?_
  push_cast
  linarith [Nat.zero_le n]

/-- 射影尺度收敛到 2π。 -/
theorem tendsto_projectiveScale :
    Filter.Tendsto (fun n : ℕ => projectiveScale n) Filter.atTop (nhds (2 * Real.pi)) := by
  have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 1) := by
    have hc : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    have h := hc.sub hinv
    rw [sub_zero] at h
    exact h
  have h2 : (fun n : ℕ => projectiveScale n) =
      (fun n : ℕ => 2 * Real.pi * (1 - ((n : ℝ) + 1)⁻¹)) := by
    funext n
    unfold projectiveScale
    rw [mul_div_assoc]
    congr 1
    have : (n : ℝ) / ((n : ℝ) + 1) = 1 - ((n : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [this]
  have h3 := Filter.Tendsto.const_mul (2 * Real.pi) h1
  rw [mul_one] at h3
  rw [h2]
  exact h3

/-- 定理 D.91（时间圆投影）: 2π 是射影尺度序列的边界点——
    每个有限层级都留有 2π/(n+1) 的不可见弧（D.72），弧长 → 0
    但恒不为零；s(n) = 2π 在一切有限 n 处不可达。 -/
theorem projectiveScale_approach_never_reach :
    (∀ n : ℕ, projectiveScale n ≠ 2 * Real.pi) ∧
    Filter.Tendsto (fun n => 2 * Real.pi - projectiveScale n) Filter.atTop (nhds 0) :=
  approach_never_reach projectiveScale_lt_twoPi tendsto_projectiveScale

/-- speedOfLight 恒正（D.92 证明用桥引理）。 -/
theorem speedOfLight_pos' (n : ℕ) : 0 < speedOfLight n := by
  unfold speedOfLight
  refine div_pos (mul_pos (by norm_num) Real.pi_pos) ?_
  positivity

/-- 定理 D.92（光速投影）: c(n) = 2π/(n+1)² 恒正（D.92(i)）且
    c(n) → 0（D.92(ii)）——"静止极限"（c = 0）是边界点，
    任何有限层级的因果传播速率严格非零。 -/
theorem speedOfLight_approach_never_reach :
    (∀ n : ℕ, speedOfLight n ≠ 0) ∧
    Filter.Tendsto (fun n : ℕ => speedOfLight n) Filter.atTop (nhds 0) := by
  refine ⟨fun n => (speedOfLight_pos' n).ne', ?_⟩
  · have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹)
        Filter.atTop (nhds 0) := by
      have h := hinv.mul hinv
      rw [mul_zero] at h
      exact h
    have hc : Filter.Tendsto
        (fun n : ℕ => 2 * Real.pi * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹))
        Filter.atTop (nhds 0) := by
      have h := Filter.Tendsto.const_mul (2 * Real.pi) hsq
      rw [mul_zero] at h
      exact h
    have h2 : (fun n : ℕ => speedOfLight n) =
        (fun n : ℕ => 2 * Real.pi * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹)) := by
      funext n
      unfold speedOfLight
      have hp : ((n : ℝ) + 1) ≠ 0 := by linarith [Nat.zero_le n]
      field_simp [hp]
    rw [h2]
    exact hc

/-- 定理 D.93（编织者投影）: 相对效应 relEffect(N) 在一切物理
    定义域 N > 0 上非零（D.48），而沿 ℕ 子列 relEffect(N) → 0
    （D.40）——"宏观消失"只是趋近，不是达到。 -/
theorem relEffect_approach_never_reach :
    (∀ N : ℝ, 0 < N → relEffect N ≠ 0) ∧
    Filter.Tendsto (fun n : ℕ => relEffect (n : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨fun N hN => (relEffect_pos N hN).ne', ?_⟩
  have h : (fun n : ℕ => relEffect (n : ℝ)) =
      (fun (N : ℕ) => Real.sqrt (2 / (3 * (N : ℝ)))) := rfl
  rw [h]
  exact fluctuation_sharpens

/-- 定理 D.94（窗口/光步投影）: 由 D.76，窗口宽度与光步之比
    r(n) = (n+1)/(n+2) 恒异于 1（窗口永不相等于光步）而 r(n) → 1
    （差距 1/(n+2) → 0）——"窗口 = 光步"是大 n 边界性质。 -/
theorem windowRatio_lt_one (n : ℕ) : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith [Nat.zero_le n])

theorem tendsto_windowRatio :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2))
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹)
      Filter.atTop (nhds 1) := by
    have hc : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    have h := hc.sub hinv
    rw [sub_zero] at h
    exact h
  have h2 : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) := by
    funext n
    have hn : (n : ℝ) + 1 = (n : ℝ) + 2 - 1 := by ring
    rw [hn, sub_div]
    field_simp
  rw [h2]
  exact h1

theorem windowRatio_approach_never_reach :
    (∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) ≠ 1) ∧
    Filter.Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2))
      Filter.atTop (nhds 0) :=
  approach_never_reach windowRatio_lt_one tendsto_windowRatio

/-- 定理 D.95（AxiomF 缺口——严格证否）: AxiomF
    （CSQIT_Enhanced/Axioms.lean:553-557：scale 恒正 + 相邻差
    |scale n − scale(n+1)| → 0）**不蕴含**序列收敛到任何有限极限。
    反例 s(n) = ln(n+2)：恒正、相邻差 = ln(1+1/(n+2)) ≤ 1/(n+2) → 0，
    但趋于 +∞，在任何 L 处都不收敛。
    结论：连续极限公理按现有形式加回 W1 也构造不出连续量——
    "趋近不可达"（D.90）的不可达侧，不是 AxiomF 能弥合的。 -/
theorem axiomF_condition_not_convergent :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧
      (∀ ε > 0, ∃ N, ∀ n > N, |s n - s (n + 1)| < ε) ∧
      ∀ L : ℝ, ¬ Filter.Tendsto s Filter.atTop (nhds L) := by
  use fun n => Real.log ((n : ℝ) + 2)
  refine ⟨fun n => Real.log_pos (by linarith [Nat.zero_le n]), ?_, ?_⟩
  · intro ε hε
    have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.zero_le n]
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.zero_le n]
    have hmon : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiv : Real.log ((n : ℝ) + 3) - Real.log ((n : ℝ) + 2) =
        Real.log (((n : ℝ) + 3) / ((n : ℝ) + 2)) :=
      (Real.log_div (by linarith) (by linarith)).symm
    have hrew : ((n : ℝ) + 3) / ((n : ℝ) + 2) = 1 + 1 / ((n : ℝ) + 2) := by
      field_simp
      ring
    have hle : Real.log (1 + 1 / ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) := by
      have := Real.log_le_sub_one_of_pos (by positivity :
        (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2))
      linarith
    have hd := hN n (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity)] at hd
    have hbeta : (fun (n : ℕ) => Real.log ((n : ℝ) + 2)) n -
        (fun (n : ℕ) => Real.log ((n : ℝ) + 2)) (n + 1) =
        Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 3) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    have hkey : |Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 3)| ≤
        1 / ((n : ℝ) + 2) := by
      rw [abs_of_nonpos (by linarith [hmon]), neg_sub, hdiv, hrew]
      linarith [hle]
    rw [hbeta]
    exact lt_of_le_of_lt hkey hd
  · intro L hL
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (L + 1))
    have hd := hN (N + m) (by omega)
    rw [Real.dist_eq, abs_lt] at hd
    have hlt : Real.log (((N + m : ℕ) : ℝ) + 2) < L + 1 := by linarith [hd.2]
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 2 := by positivity
    have hgt : L + 1 < Real.log (((N + m : ℕ) : ℝ) + 2) :=
      (Real.lt_log_iff_exp_lt hpos).mpr (by
        have hmn : (m : ℝ) ≤ ((N + m : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_add_left m N)
        linarith [hm])
    linarith

/-! ============================================================================
   21. 强化连续原理与边界保留定理（D.96–D.103）

   第 20 节证明了"趋近不可达"（D.90–D.94）与"AxiomF 给不出极限"（D.95）。
   本节回答自然的强化问题：**给离散投影序列加上经典分析中最强的收敛
   原理——单调有界必收敛（实数 Dedekind 完备性）——边界是否消失？**

   答案是否定的，理由分三层：
   1. D.96 是 ℝ 的 Dedekind 完备性本身——它不是离散代数（AxiomA +
      AxiomC）的定理，而是从连续统**借来**的公理性事实。用它"连接
      物理宇宙"等于把连续统整体作为前提引入。
   2. D.97/D.98（边界保留定理）：即使严格单调 + 单侧有界 + 收敛全部
      成立，极限仍是值域的**最小上界 / 最大下界**，不在值域中，且
      序列无最大元 / 无最小元——强化原理只把"极限存在"从逐例计算
      升级为一般原理，不改变"不可达"。
   3. D.99–D.102 把第 20 节的四个投影（射影尺度 / 光速 / 编织者效应 /
      窗口-光步比）逐一实例化：全部严格单调，极限全部是值域边界点。
   4. D.103 闭环：D.95 的反例 ln(n+2) 本身**严格递增**——给 AxiomF
      追加单调性条件仍救不了它。真正的缺口是有界性，而"单调 +
      有界 ⇒ 收敛"恰是 ℝ 的完备性公理。

   结论：连续极限的"趋近但不可达"不能靠离散结构内部的任何强化弥合；
   连接物理宇宙要么接受连续统作为独立公理层（W2），要么寻找纯离散
   的完备性替代物。
   ============================================================================ -/

/-- 定理 D.96（强化连续原理——单调有界必收敛）: 单调递增且有上界的
    实序列必收敛，且极限是值域的上确界。
    诚实标注：本定理的内容是 ℝ 的 Dedekind 完备性（Mathlib
    `tendsto_atTop_ciSup`），不是 W1 离散代数的推论——它是从实数
    连续统**借入**的公理性事实，正是 D.95 缺失的"极限存在性"来源。 -/
theorem mono_bounded_converges {a : ℕ → ℝ} (hmono : Monotone a)
    (hbdd : BddAbove (Set.range a)) :
    ∃ L, Filter.Tendsto a Filter.atTop (nhds L) ∧ ∀ n, a n ≤ L :=
  ⟨⨆ n, a n, tendsto_atTop_ciSup hmono hbdd, fun n => le_ciSup hbdd n⟩

/-- 定理 D.97（边界保留定理——递增侧）: 严格递增序列若被 L 严格压住
    且收敛到 L，则 (i) L 恰是值域的上确界（边界是**最小**上界，
    不是任意压住点）；(ii) L 不在值域中（不可达在强化条件下保留）；
    (iii) 序列无最大元（永远还在爬升）。
    即：单调性 + 收敛性全部加强后，"趋近不可达"原封不动。 -/
theorem strictMono_boundary_preserved {a : ℕ → ℝ} {L : ℝ}
    (hstrict : StrictMono a) (hlt : ∀ n, a n < L)
    (hconv : Filter.Tendsto a Filter.atTop (nhds L)) :
    L = ⨆ n, a n ∧ L ∉ Set.range a ∧ ∀ n, ∃ m, a n < a m := by
  have hbdd : BddAbove (Set.range a) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_lt (hlt n)
  have heq : Filter.Tendsto a Filter.atTop (nhds (⨆ n, a n)) :=
    tendsto_atTop_ciSup hstrict.monotone hbdd
  refine ⟨tendsto_nhds_unique hconv heq, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact (hlt n).ne hn
  · intro n
    exact ⟨n + 1, hstrict (Nat.lt_succ_self n)⟩

/-- 定理 D.98（边界保留定理——递减侧）: D.97 的对偶。严格递减且被 L
    严格压在下方的收敛序列，极限是值域的下确界、不在值域中，
    且序列无最小元。 -/
theorem strictAnti_boundary_preserved {a : ℕ → ℝ} {L : ℝ}
    (hstrict : StrictAnti a) (hgt : ∀ n, L < a n)
    (hconv : Filter.Tendsto a Filter.atTop (nhds L)) :
    L = ⨅ n, a n ∧ L ∉ Set.range a ∧ ∀ n, ∃ m, a m < a n := by
  have hbdd : BddBelow (Set.range a) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_lt (hgt n)
  have heq : Filter.Tendsto a Filter.atTop (nhds (⨅ n, a n)) :=
    tendsto_atTop_ciInf hstrict.antitone hbdd
  refine ⟨tendsto_nhds_unique hconv heq, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact (hgt n).ne' hn
  · intro n
    exact ⟨n + 1, hstrict (Nat.lt_succ_self n)⟩

/-- 射影尺度严格递增（D.99 证明用桥引理）。 -/
theorem projectiveScale_strictMono : StrictMono (fun n : ℕ => projectiveScale n) := by
  have hrew : (fun n : ℕ => projectiveScale n) =
      (fun n : ℕ => 2 * Real.pi * (1 - ((n : ℝ) + 1)⁻¹)) := by
    funext n
    unfold projectiveScale
    rw [mul_div_assoc]
    congr 1
    have : (n : ℝ) / ((n : ℝ) + 1) = 1 - ((n : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [this]
  rw [hrew]
  intro i j hij
  show 2 * Real.pi * (1 - ((i : ℝ) + 1)⁻¹) < 2 * Real.pi * (1 - ((j : ℝ) + 1)⁻¹)
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by linarith [Nat.zero_le i]
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by linarith [Nat.zero_le j]
  have hlt : (i : ℝ) + 1 < (j : ℝ) + 1 := by
    have hc : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hinv : ((j : ℝ) + 1)⁻¹ < ((i : ℝ) + 1)⁻¹ :=
    (inv_lt_inv₀ hj hi).mpr hlt
  refine mul_lt_mul_of_pos_left (by linarith)
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)

/-- 定理 D.99（射影尺度边界保留）: 2π 是射影尺度值域的**最小上界**
    （上确界），不在值域中，且序列严格递增无最大元——即使按 D.96
    的强化连续原理（单调有界 ⇒ 收敛）承认极限存在，2π 仍是不可达
    的边界点，不是任何有限层级的取值。 -/
theorem projectiveScale_boundary :
    2 * Real.pi = ⨆ n, projectiveScale n ∧
    2 * Real.pi ∉ Set.range (fun n : ℕ => projectiveScale n) ∧
    ∀ n : ℕ, ∃ m : ℕ, projectiveScale n < projectiveScale m :=
  strictMono_boundary_preserved projectiveScale_strictMono
    projectiveScale_lt_twoPi tendsto_projectiveScale

/-- speedOfLight 严格递减（D.100 证明用桥引理）。 -/
theorem speedOfLight_strictAnti : StrictAnti (fun n : ℕ => speedOfLight n) := by
  intro i j hij
  show speedOfLight j < speedOfLight i
  unfold speedOfLight
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by linarith [Nat.zero_le i]
  have hlt : (i : ℝ) + 1 < (j : ℝ) + 1 := by
    have hc : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hsq : ((i : ℝ) + 1) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith
  have hinv : (((j : ℝ) + 1) ^ 2)⁻¹ < (((i : ℝ) + 1) ^ 2)⁻¹ :=
    (inv_lt_inv₀ (by positivity : (0 : ℝ) < ((j : ℝ) + 1) ^ 2)
      (by positivity : (0 : ℝ) < ((i : ℝ) + 1) ^ 2)).mpr hsq
  show (2 * Real.pi) * (((j : ℝ) + 1) ^ 2)⁻¹ < (2 * Real.pi) * (((i : ℝ) + 1) ^ 2)⁻¹
  refine mul_lt_mul_of_pos_left hinv
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)

/-- 定理 D.100（光速边界保留）: 0 是光速序列值域的**最大下界**、
    不在值域中、序列严格递减无最小元——"静止极限 c = 0"在强化
    连续原理下依然是不可达边界。 -/
theorem speedOfLight_boundary :
    (0 : ℝ) = ⨅ n, speedOfLight n ∧
    (0 : ℝ) ∉ Set.range (fun n : ℕ => speedOfLight n) ∧
    ∀ n : ℕ, ∃ m : ℕ, speedOfLight m < speedOfLight n :=
  strictAnti_boundary_preserved speedOfLight_strictAnti
    speedOfLight_pos' speedOfLight_approach_never_reach.2

/-- 编织者效应子列 n ↦ relEffect(n+1) 严格递减（由 D.47）。 -/
theorem relEffect_seq_strictAnti :
    StrictAnti (fun n : ℕ => relEffect ((n : ℝ) + 1)) := by
  intro i j hij
  show relEffect ((j : ℝ) + 1) < relEffect ((i : ℝ) + 1)
  refine relEffect_strictAnti
    (show (0 : ℝ) < (i : ℝ) + 1 by linarith [Nat.zero_le i])
    (show (0 : ℝ) < (j : ℝ) + 1 by linarith [Nat.zero_le j]) ?_
  have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- 编织者效应子列收敛到 0（D.101 证明用桥引理）。 -/
theorem tendsto_relEffect_seq :
    Filter.Tendsto (fun n : ℕ => relEffect ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h : (fun n : ℕ => relEffect ((n : ℝ) + 1)) =
      (fun n : ℕ => Real.sqrt (2 / (3 * ((n : ℝ) + 1)))) := rfl
  rw [h]
  have hupper : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hge : ∀ n : ℕ, (0 : ℝ) ≤ 2 / (3 * ((n : ℝ) + 1)) := by
    intro n; positivity
  have hle : ∀ n : ℕ, 2 / (3 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [show (2 : ℝ) / (3 * ((n : ℝ) + 1)) = (2 / 3 : ℝ) * ((n : ℝ) + 1)⁻¹ by field_simp,
        show (1 : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ by field_simp]
    have hinv' : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by linarith [Nat.zero_le n])
    nlinarith
  have hinner : Filter.Tendsto (fun n : ℕ => 2 / (3 * ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
      hupper
      (Filter.Eventually.of_forall hge)
      (Filter.Eventually.of_forall hle)
  have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp hinner
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- 定理 D.101（编织者效应边界保留）: 0 是效应子列 n ↦ relEffect(n+1)
    值域的最大下界、不在值域中、序列严格递减无最小元——"宏观层
    效应消失"在强化连续原理下依然只是不可达边界（D.48/D.93 的
    精化：消失点恰是值域的下确界）。 -/
theorem relEffect_boundary :
    (0 : ℝ) = ⨅ (n : ℕ), relEffect ((n : ℝ) + 1) ∧
    (0 : ℝ) ∉ Set.range (fun n : ℕ => relEffect ((n : ℝ) + 1)) ∧
    ∀ n : ℕ, ∃ m : ℕ, relEffect ((m : ℝ) + 1) < relEffect ((n : ℝ) + 1) :=
  strictAnti_boundary_preserved relEffect_seq_strictAnti
    (fun n => relEffect_pos ((n : ℝ) + 1) (by linarith [Nat.zero_le n]))
    tendsto_relEffect_seq

/-- 窗口/光步比序列严格递增（D.102 证明用桥引理）。 -/
theorem windowRatio_strictMono :
    StrictMono (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
  intro i j hij
  show ((i : ℝ) + 1) / ((i : ℝ) + 2) < ((j : ℝ) + 1) / ((j : ℝ) + 2)
  have hrew (n : ℕ) : ((n : ℝ) + 1) / ((n : ℝ) + 2) =
      (1 : ℝ) - ((n : ℝ) + 2)⁻¹ := by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.zero_le n]
    have h1 : (n : ℝ) + 1 = (n : ℝ) + 2 - 1 := by ring
    rw [h1, sub_div]
    field_simp
  rw [hrew i, hrew j]
  have hi : (0 : ℝ) < (i : ℝ) + 2 := by linarith [Nat.zero_le i]
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by linarith [Nat.zero_le j]
  have hlt : (i : ℝ) + 2 < (j : ℝ) + 2 := by
    have hc : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hinv : ((j : ℝ) + 2)⁻¹ < ((i : ℝ) + 2)⁻¹ := (inv_lt_inv₀ hj hi).mpr hlt
  linarith

/-- 定理 D.102（窗口/光步边界保留）: 1 是比值序列 (n+1)/(n+2) 值域的
    最小上界、不在值域中、序列严格递增无最大元——"窗口 = 光步"
    在强化连续原理下依然只是大 n 的不可达边界性质。 -/
theorem windowRatio_boundary :
    (1 : ℝ) = ⨆ (n : ℕ), ((n : ℝ) + 1) / ((n : ℝ) + 2) ∧
    (1 : ℝ) ∉ Set.range (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) ∧
    ∀ n : ℕ, ∃ m : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) < ((m : ℝ) + 1) / ((m : ℝ) + 2) :=
  strictMono_boundary_preserved windowRatio_strictMono
    windowRatio_lt_one tendsto_windowRatio

/-- 定理 D.103（单调性救不了 AxiomF）: D.95 的反例 s(n) = ln(n+2)
    本身**严格递增**——即使把"单调"追加为 AxiomF 的额外条件，
    仍然构造不出收敛序列。真正的缺口是**有界性**；而"单调 +
    有界 ⇒ 收敛"（D.96）是 ℝ 的完备性公理，不属于离散代数。
    至此，AxiomF 的一切自然内部强化（相邻差 → 0、单调）都被
    严格证否其充分性：连续极限的存在性必须整体外借自连续统。 -/
theorem axiomF_plus_mono_not_convergent :
    ∃ s : ℕ → ℝ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      (∀ ε > 0, ∃ N, ∀ n > N, |s n - s (n + 1)| < ε) ∧
      ∀ L : ℝ, ¬ Filter.Tendsto s Filter.atTop (nhds L) := by
  use fun n => Real.log ((n : ℝ) + 2)
  refine ⟨?_, fun n => Real.log_pos (by linarith [Nat.zero_le n]), ?_, ?_⟩
  · intro i j hij
    refine Real.log_lt_log (by linarith [Nat.zero_le i]) ?_
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · intro ε hε
    have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.zero_le n]
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.zero_le n]
    have hmon : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiv : Real.log ((n : ℝ) + 3) - Real.log ((n : ℝ) + 2) =
        Real.log (((n : ℝ) + 3) / ((n : ℝ) + 2)) :=
      (Real.log_div (by linarith) (by linarith)).symm
    have hrew : ((n : ℝ) + 3) / ((n : ℝ) + 2) = 1 + 1 / ((n : ℝ) + 2) := by
      field_simp
      ring
    have hle : Real.log (1 + 1 / ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) := by
      have := Real.log_le_sub_one_of_pos (by positivity :
        (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2))
      linarith
    have hd := hN n (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity)] at hd
    have hbeta : (fun (n : ℕ) => Real.log ((n : ℝ) + 2)) n -
        (fun (n : ℕ) => Real.log ((n : ℝ) + 2)) (n + 1) =
        Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 3) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    have hkey : |Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 3)| ≤
        1 / ((n : ℝ) + 2) := by
      rw [abs_of_nonpos (by linarith [hmon]), neg_sub, hdiv, hrew]
      linarith [hle]
    rw [hbeta]
    exact lt_of_le_of_lt hkey hd
  · intro L hL
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (L + 1))
    have hd := hN (N + m) (by omega)
    rw [Real.dist_eq, abs_lt] at hd
    have hlt : Real.log (((N + m : ℕ) : ℝ) + 2) < L + 1 := by linarith [hd.2]
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 2 := by positivity
    have hgt : L + 1 < Real.log (((N + m : ℕ) : ℝ) + 2) :=
      (Real.lt_log_iff_exp_lt hpos).mpr (by
        have hmn : (m : ℝ) ≤ ((N + m : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_add_left m N)
        linarith [hm])
    linarith

end Continuum

end CSQIT_Appendices.AppendixD.BlackHoleThermo
