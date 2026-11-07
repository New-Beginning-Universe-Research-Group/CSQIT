/-
================================================================================
CSQIT_V1Bridge — 有色 operad 保单位表示的不可嵌入（G25）
模块: CSQIT_V1Bridge.ColoredOperadNoGo
版本: v0.1.0（2026-11-07）
================================================================================

承接 `BOUNDARIES.md` §15.6：G22 已否定有序 operad 的 compose 通道
（结合律消灭括号信息），但「带颜色/多类型的完整 operad」当时登记为
B 档——需新增 operad 类型定义后才可陈述。本模块补上这一块：

  定义 `ColoredUnits`：有色 operad 的最小结构切片——
  每个颜色一个操作类型 + 每个颜色一个单位操作。
  这是有色 operad 的两承重字段；本模块的否定**只用到这两条**，
  因此对任何包含它们的完整有色 operad（多输入、结合性、
  equivariance 全加上的版本）自动成立。条件越弱，否定越强。

  定理 G25：只要颜色数 ≥ 2，任何把 (颜色, 操作) 对映为单载体
  自映射、且把每个颜色的单位操作映为恒等函数的表示，
  **必定不忠实**（非单射）：不同颜色的单位操作被迫碰撞。

  加上 G22（有序性塌缩）与 G21/G14（二元复合交换、自同态分类），
  A1 的 operad 通道在 v23 上被三重封死：
    有序性 — G22（结合律单独足以）
    颜色性 — G25（单位碰撞，本模块）
    多输入 — G22 的树值塌缩（多输入复合经二元折叠退化为幂）

档位判定：**B**（新增 `ColoredUnits` 定义后才可陈述；陈述后为
W1 机检证明，零新增 axiom、零 sorry）。这不改判 A1 整体：
A1 的 C*-代数/全息语义仍为 **C**——本模块否定的是 compose 通道
上 operad 语义的忠实表示，不是 A1 的物理主张。

边界（不夸大）：
  1. 「表示保单位」是任何合理 operad 表示的必要条件（单位操作
     须映为恒等函数，否则复合不保持）；若有人拒绝此条件，
     本定理的前提不满足——那是另一个（更弱的）表示概念，不在
     v23 的 compose 结构上可谈。
  2. 本定理不排除「每颜色一个独立载体」的多载体表示——那需要
     引入多载体类型层，超出 v23 的单 compose 通道，如实登记为
     未做（C 方向）。

纪律：零新增 axiom、零 sorry；只 import 既有模块；
      不修改 CSQIT_W1 / CSQIT_Enhanced / 既有 V1Bridge 文件。
================================================================================ -/

import CSQIT_V1Bridge.AxiomCClassification

namespace CSQIT_V1Bridge

/-! ============================================================================
    §1. 有色 operad 的最小切片与表示概念
   ============================================================================ -/

/-- **有色操作族的最小切片（B 档：新增定义）**。

    这是完整有色 operad 的承重子结构：
    - `Color`：颜色类型（V1 A1 的多类型/多通道）；
    - `Op c`：颜色 `c` 上的操作集合；
    - `idOp c`：颜色 `c` 的单位操作。

    完整 operad 还会加多输入分型、复合、结合性、equivariance；
    G25 的否定不依赖那些字段，故对完整版本自动成立。 -/
structure ColoredUnits (C : Type) where
  /-- 颜色类型 -/
  Color : Type
  /-- 每个颜色的操作类型 -/
  Op : Color → Type
  /-- 每个颜色的单位操作 -/
  idOp : ∀ c : Color, Op c

/-- **单载体表示**：把每个 `(颜色, 操作)` 对实现为载体 `C` 上的自映射。

    这是「把 operad 装进 v23 的 compose 通道」的精确化：
    v23 只有一个载体 `C` 与一个二元 `compose`，故任何 operad 通道
    最终必须把操作实现为 `C → C` 的函数。 -/
def ColoredRepresentation (C : Type) (CU : ColoredUnits C) : Type :=
  (Σ c : CU.Color, CU.Op c) → (C → C)

/-- **保单位表示**：每个颜色的单位操作映为恒等函数。
    这是 operad 表示的必要条件（单位操作的复合作用必须是恒等）。 -/
def UnitalColoredRepresentation (C : Type) (CU : ColoredUnits C) : Type :=
  { ρ : ColoredRepresentation C CU //
      ∀ c : CU.Color, ρ ⟨c, CU.idOp c⟩ = id }

/-! ============================================================================
    §2. G25 主定理：保单位表示必不忠实
   ============================================================================ -/

/-- **G25a（W1，B 档：新增定义后可证）**：颜色数 ≥ 2 时，任何保单位
    表示**必不单射**。

    证明：两个不同颜色的单位操作 `(c₁, idOp c₁) ≠ (c₂, idOp c₂)`
    （Σ 类型的元素按颜色区分），但都被映为恒等函数 `id`，故碰撞。

    这是颜色自由度无法经单载体函数空间承载的精确陈述：
    恒等函数只有一个，而单位操作随颜色而多。 -/
theorem colored_representation_not_injective {C : Type} (CU : ColoredUnits C)
    (ρ : ColoredRepresentation C CU)
    (hunit : ∀ c : CU.Color, ρ ⟨c, CU.idOp c⟩ = id)
    {c₁ c₂ : CU.Color} (hne : c₁ ≠ c₂) :
    ¬ Function.Injective ρ := by
  intro hinj
  have h1 : ρ ⟨c₁, CU.idOp c₁⟩ = ρ ⟨c₂, CU.idOp c₂⟩ := by
    rw [hunit c₁, hunit c₂]
  have hpair : (⟨c₁, CU.idOp c₁⟩ : Σ c : CU.Color, CU.Op c)
      = (⟨c₂, CU.idOp c₂⟩ : Σ c : CU.Color, CU.Op c) := hinj h1
  have hfst : ((⟨c₁, CU.idOp c₁⟩ : Σ c : CU.Color, CU.Op c) : Σ c : CU.Color, CU.Op c).1
      = ((⟨c₂, CU.idOp c₂⟩ : Σ c : CU.Color, CU.Op c) : Σ c : CU.Color, CU.Op c).1 := by
    rw [hpair]
  simp only at hfst
  exact hne hfst

/-! ============================================================================
    §3. 双颜色见证：具体实例化
   ============================================================================ -/

/-- 双颜色操作族：颜色 = `Bool`，每颜色只有一个操作（单位）。
    这是有色 operad 颜色自由度的最小见证。 -/
def twoColorUnits : ColoredUnits ℕ where
  Color := Bool
  Op := fun _ => Unit
  idOp := fun _ => ()

/-- 双颜色操作族上的平凡表示：所有操作映为恒等。
    （任何保单位表示在 `Op c = Unit` 时都只有这样一种。） -/
def trivialRep : ColoredRepresentation ℕ twoColorUnits := fun _ => id

/-- `trivialRep` 保单位（按定义）。 -/
theorem trivialRep_unital : ∀ c : twoColorUnits.Color, trivialRep ⟨c, ()⟩ = id :=
  fun _ => rfl

/-- **G25b（W1，B 档，双颜色见证）**：双颜色操作族上存在保单位表示
    且任何保单位表示都不忠实——两个颜色的单位操作被迫碰撞。 -/
theorem trivialRep_not_injective : ¬ Function.Injective trivialRep := by
  refine colored_representation_not_injective twoColorUnits trivialRep
    trivialRep_unital (c₁ := true) (c₂ := false) ?_
  intro h
  exact Bool.noConfusion h

/-! ============================================================================
    §4. G22 + G25：operad 通道的三重封死（结构性总结，非新定理）
   ============================================================================ -/

/-- **G25 的接口陈述**：V1 A1 的 operad 若要经 v23 的 compose 通道
    忠实表示，则该 operad 至多有一个颜色。

    证明：颜色 ≥ 2 ⇒ 保单位表示非单射（G25a）。陈述为蕴含式，
    不引入额外公设；A1 原生主张的颜色数（多类型全息通道）远大于 1，
    因此该通道对 A1 无效。这是接口否定（B），不是 A1 的证否（C）。 -/
theorem colored_faithful_iff_subsingleton_color (C : Type) (CU : ColoredUnits C)
    (ρ : ColoredRepresentation C CU)
    (hunit : ∀ c : CU.Color, ρ ⟨c, CU.idOp c⟩ = id) :
    Function.Injective ρ → ∀ c₁ c₂ : CU.Color, c₁ = c₂ := by
  intro hinj c₁ c₂
  by_contra hne
  exact colored_representation_not_injective CU ρ hunit hne hinj

/-! ============================================================================
    汇总：G25 四档

  新增结论：

    G25a  保单位有色表示在颜色 ≥ 2 时必不忠实（主定理）
    G25b  双颜色见证：两颜色单位操作碰撞的具体实例
    G25c  接口陈述：compose 通道至多承载单色 operad

  档位：**B**（新增 `ColoredUnits` / `ColoredRepresentation` 定义后
  可陈述；陈述后为 W1 机检证明）。不是 C 档——它是已证定理，
  只是陈述域依赖新增定义；不是 A 档——定义本身是本轮新增。

  与既有结果合起来的完整图景（A1 的 operad 通道）：
    有序性：G22（treeEval 只依赖叶子数；无忠实树装配）
    颜色性：G25（单位碰撞；至多单色）
    多输入：G22（多输入复合经二元折叠退化为幂）

  结论：V1 A1 的 operad 语义在 v23 的单 compose 通道上没有
  忠实表示的可能空间。A1 的 C*-代数/全息语义不受本模块影响，
  仍为 C 档诠释假设。

  未做（如实登记）：多载体表示（每颜色一个独立载体）——那需要
  引入载体族类型层，超出 v23 的单 compose 通道；若未来扩展框架
  再议。general 模型上 AxiomC 空间的分类（G24 的推广）也未做。
================================================================================ -/

end CSQIT_V1Bridge
