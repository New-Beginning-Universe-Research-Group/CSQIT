/-
================================================================================
CSQIT_NetDiff — 编织的「作用-反作用群体差」最小形式化实验层
模块: CSQIT_NetDiff.NetDiff
版本: v0.1.0（2026-12-23）
分支: exp/netdiff

纪律（本项目既有硬约束）：
  · 不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge / CSQIT_LayerTower /
    CSQIT_LayerCuts / CSQIT_Bridge / CSQIT_WeaveBridge / CSQIT_TimeScale
    任何文件；
  · 不碰任何 tag（paper-v23 ~ paper-v23.3 不可变）；
  · 零新增 axiom、零 sorry、零 native_decide；
  · 不进 default_target，不改变现有全量构建的口径。

本模块要形式化的对象（用户 2026-12-23 提出的物理直觉）：
  「编织效应有作用和反作用，在群体里面，作用和反作用的群体差以后才显示出
    最终的值。」

形式化策略：把「群体差」取为群论交换子（先 a 后 b 与先 b 后 a 之差的规范
形态），然后证明三件事：
  1. 阿贝尔层净差恒为 1 —— 作用与反作用两两相消，净效应不可观测；
  2. CSQIT 的两条现役通道（振幅层 ℂ 值乘性、输出层右投影）都属于阿贝尔
     影子，故净差在其中必然为零；
  3. 非阿贝尔层存在净差非零的具体见证（S₃ = Perm (Fin 3)），即「群体差
     能显示出来」在数学上并非空话，但它要求非交换结构，现有公理集不提供。

诚实边界：本模块只确立「哪一层能承载群体差」的结构判据。净差与物理量之间
仍无桥（W2/W3 未形式化），本模块不构成预言、不升格任何账本条目。
================================================================================ -/

import Mathlib.GroupTheory.Perm.Basic
import CSQIT_W1.Foundation
import CSQIT_W1.CoreCollapse

namespace CSQIT_NetDiff

open CSQIT_W1.Foundation

/-! ============================================================================
   §1. 群体差（净差）的定义
   ============================================================================ -/

/-- **群体差 / 净差**：先作用 `a` 再作用 `b`，与先作用 `b` 再作用 `a`，两者之间
    的「差」取群论交换子 `a * b * a⁻¹ * b⁻¹`。

    读法：`a` 是作用，`b` 是随后施加的反作用；若二者可交换，乘积顺序无关，
    交换子退化为单位元，净效应不可观测；只有不可交换时，才留下非平凡的残差。 -/
def netDiff {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-! ============================================================================
   §2. 阿贝尔层：净差恒为单位元
   ============================================================================ -/

/-- 同一作用与其自身：群体差恒为 1。即「作用与反作用同源时完全相消」。 -/
@[simp] theorem netDiff_self {G : Type*} [Group G] (a : G) : netDiff a a = 1 := by
  unfold netDiff
  rw [mul_inv_cancel_right, mul_inv_cancel]

/-- **可交换即不可观测**：若 `a`、`b` 可交换，则群体差为 1。 -/
theorem netDiff_eq_one_of_comm {G : Type*} [Group G] (a b : G) (h : a * b = b * a) :
    netDiff a b = 1 := by
  unfold netDiff
  rw [h, mul_inv_cancel_right, mul_inv_cancel]

/-- **阿贝尔层判据**：在交换群里，任何一对作用-反作用的群体差都恒为 1。

    这就是「阿贝尔影子看不见群体差」的精确陈述：净效应不是被抵消了，而是
    在该层根本没有可分辨的残差。 -/
theorem netDiff_eq_one {G : Type*} [CommGroup G] (a b : G) : netDiff a b = 1 :=
  netDiff_eq_one_of_comm a b (mul_comm a b)

/-! ============================================================================
   §3. CSQIT 现役两条通道都落在阿贝尔影子里
   ============================================================================ -/

/-- **振幅层**：`AxiomC.amplitude : C → ℂ` 的取值落在单位群 `ℂˣ`（由
    `amplitude_ne_zero` 保证可逆），而 `ℂˣ` 是交换群，因此任意两条规则的振幅
    群体差恒为 1。

    含义：振幅账本对「先 α 后 β」与「先 β 后 α」完全不可分辨——乘性振幅不
    记录作用顺序，故不可能承载「作用与反作用之差」。 -/
theorem amplitude_netDiff_eq_one {M C : Type*} [A : AxiomA M C] [Cx : AxiomC M C]
    (α β : C) :
    netDiff (Units.mk0 (Cx.amplitude α) (amplitude_ne_zero α))
      (Units.mk0 (Cx.amplitude β) (amplitude_ne_zero β)) = 1 :=
  netDiff_eq_one _ _

/-- **输出层**：`compose_output` 是右投影，故「先 α 后 β、再与先 β 后 α 复合」的
    输出等于 `output α`——秩序信息被最后一步覆盖，没有任何累加残差。

    这是「反作用无处安放」在输出层的精确形态：输出层不是记账，而是覆盖。 -/
theorem output_netDiff_is_last {M C : Type*} [A : AxiomA M C] (α β : C) :
    A.output (A.compose (A.compose α β) (A.compose β α)) = A.output α := by
  rw [A.compose_output, A.compose_output]

/-- 输入的对照事实：`input` 在 `AxiomA` 下恒为空（引用 `CoreCollapse` 的
    核心坍缩定理，此处只作记录，不重复证明）。 -/
theorem input_channel_empty {M C : Type*} [A : AxiomA M C] (α : C) :
    A.input α = [] :=
  CSQIT_W1.CoreCollapse.input_must_be_empty α

/-! ============================================================================
   §4. 非阿贝尔层：净差可以非零（具体见证）
   ============================================================================ -/

/-- **非阿贝尔见证**：在 `S₃`（= `Equiv.Perm (Fin 3)`）中取两个换位，
    其群体差不是单位元。

    含义：「群体差显示出来」在数学上非空话，但代价是必须放弃交换性。 -/
theorem perm_netDiff_ne_one :
    netDiff (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by
  decide

/-- **存在性陈述**：存在一个群及其两个元素，使群体差非平凡。 -/
theorem exists_ne_one_netDiff :
    ∃ (G : Type) (_ : Group G) (a b : G), netDiff a b ≠ 1 :=
  ⟨Equiv.Perm (Fin 3), inferInstance, Equiv.swap (0 : Fin 3) 1,
    Equiv.swap (1 : Fin 3) 2, perm_netDiff_ne_one⟩

/-! ============================================================================
   §5. 判读（非定理，注释形式保留）
   ============================================================================

   把 §2–§4 合起来，得到一条结构判据：

     **群体差能否被观测，取决于承载它的代数层是否非阿贝尔。**

   · 阿贝尔层（ℂ 振幅、右投影输出）：净差 ≡ 1，作用与反作用恒相消；
   · 非阿贝尔层（如 S₃、PSL(2,7)）：净差可非零，群体差才「显示出来」。

   这与本仓库既有的严格证否结果自洽而非冲突：此前那些「证否」全部在阿贝尔
   影子里完成，证的是「阿贝尔层看不见群体差」，不是「群体差不存在」。

   但必须同时写清三条边界：
   1. 非阿贝尔化不推翻任何既有定理，它只是指出既有定理的适用范围；
   2. 引入非阿贝尔层需要新公理，违反「零新增公理」纪律，只能作为独立实验层，
      且不得进入论文与 tag；
   3. 净差是群论量，与物理量之间没有桥（W2/W3 未形式化），不得据此宣称预言；
      更不得用群阶（如 168）去反凑任何物理常数（27 号文档 M6 纪律）。
   ============================================================================ -/

end CSQIT_NetDiff
