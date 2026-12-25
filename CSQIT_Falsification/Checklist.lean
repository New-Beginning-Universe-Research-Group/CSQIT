/-
  判伪核对单（2026-12-25）：P-01 判伪口径 A/B 的完整机械动作面。

  目标：账本口径 A/B 各自要求「排除若干非幽灵机制解释 + 映射成立 +
  w_DE 本体穿越 −1 达 5σ」。本模块把排除条件、显著性与映射前提合成
  单一可判定谓词，并证明三件事：
  · 口径包含：口径 B 证伪蕴含口径 A 证伪（B 的排除清单更严）；
  · 排除必要性：排除条件不是装饰——任何一项缺失，即使穿越与显著性
    都成立，判伪也不触发；并给出具体反例（有穿越数据、排除集为空、
    判伪不触发）；
  · 可分解性：判伪判定等价于有限个可独立核对的条目的合取——
    2027 年数据到达后，逐项代入即可。

  分档（诚实边界）：
  · 谓词定义与合取定理：W1——纯逻辑。
  · 排除条件的内容（哪些解释算非幽灵机制、如何排除）：W2/W3，
    属账本记录与数据侧事实，本模块只把它们作为任意命题字段。
  · 5σ 的统计含义：W3，显著性只作为任意命题参数进入。
  · 「映射成立」：W2 显式假设，由 CosmicTimeMap 结构承载。

  零新增 axiom、零 sorry；公理审计仅标准三公理或更少。
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import CSQIT_CosmicTime.CosmicTimeMap

namespace CSQIT.Falsification

open CSQIT.CosmicTime

/-! ## 阶段一：排除条件清单 -/

/-- **排除条件集（账本口径的形式化载体）**：七个命题字段对应账本
P-01 记录的七类非幽灵机制解释（2026-12-25 口径 B 扩为七类，第七类
KGB/对称恢复暗能量来源 arXiv 2612.31547）。字段内容（如何排除、证据
强度）属数据侧与账本记录（W2/W3），本结构只固定「判伪前须核对哪些项」。 -/
structure ExclusionSet where
  /-- 排除相互作用暗能量（IDE）解释。 -/
  noIDE : Prop
  /-- 排除修改引力（MG）解释。 -/
  noMG : Prop
  /-- 排除动力学暗能量参数化（DDE）解释。 -/
  noDDE : Prop
  /-- 排除暗区快速相变解释。 -/
  noPhaseTransition : Prop
  /-- 排除与暗物质耦合的超轻标量场（「哈勃尺度暗力」）解释。 -/
  noScalarFifthForce : Prop
  /-- 排除示踪物依赖/巡天系统误差解释。 -/
  noTracerArtifact : Prop
  /-- 排除对称恢复暗能量（KGB）解释。 -/
  noKGB : Prop

/-- **口径 A 的排除清单（W1 定义）**：较宽口径只需排除 IDE 与 MG。 -/
abbrev criterionAExclusions (E : ExclusionSet) : Prop := E.noIDE ∧ E.noMG

/-- **口径 B 的排除清单（W1 定义）**：最严口径排除全部七类。 -/
abbrev criterionBExclusions (E : ExclusionSet) : Prop :=
  E.noDDE ∧ E.noIDE ∧ E.noMG ∧ E.noPhaseTransition ∧ E.noScalarFifthForce ∧
    E.noTracerArtifact ∧ E.noKGB

/-! ## 阶段二：判伪核对单谓词 -/

/-- **口径 A 判伪核对单（W1 定义）**：映射结构下 N 侧穿越 −1、显著性
判定成立、且口径 A 排除清单全部核对通过。 -/
abbrev FalsifyA (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop) (E : ExclusionSet) :
    Prop :=
  FalsifiedN M w sig ∧ criterionAExclusions E

/-- **口径 B 判伪核对单（W1 定义）**：同上，排除清单取最严。 -/
abbrev FalsifyB (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop) (E : ExclusionSet) :
    Prop :=
  FalsifiedN M w sig ∧ criterionBExclusions E

/-- **口径包含（W1）**：口径 B 证伪蕴含口径 A 证伪——B 的排除清单
包含 A 所需的全部两项。反向不成立（A 允许 DDE 等解释存留）。 -/
theorem falsifyA_of_falsifyB (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop)
    (E : ExclusionSet) (h : FalsifyB M w sig E) : FalsifyA M w sig E := by
  obtain ⟨hf, _, hIDE, hMG, _, _, _, _⟩ := h
  exact ⟨hf, hIDE, hMG⟩

/-- **排除必要性（W1）**：判伪触发蕴含排除清单已核对通过——
排除条件是判伪的必要条件，不是事后补充的解释。 -/
theorem exclusions_of_falsifyA (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop)
    (E : ExclusionSet) (h : FalsifyA M w sig E) : criterionAExclusions E :=
  h.2

/-- **排除不是装饰（W1）**：任一排除项缺失，判伪不触发——即使
穿越与显著性都成立。 -/
theorem not_falsifyA_of_noIDE (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop)
    (E : ExclusionSet) (h : ¬ E.noIDE) : ¬ FalsifyA M w sig E := by
  rintro ⟨_, hE, _⟩
  exact h hE

/-- **穿越必要性（W1）**：无穿越则判伪不触发。 -/
theorem not_falsifyA_of_not_downCross (M : CosmicTimeMap) (w : ℝ → ℝ)
    (sig : Prop) (E : ExclusionSet) (h : ¬ DownCrossN M w) :
    ¬ FalsifyA M w sig E := by
  rintro ⟨⟨hN, _⟩, _, _⟩
  exact h hN

/-- **显著性必要性（W1）**：显著性不达标则判伪不触发。 -/
theorem not_falsifyA_of_not_sig (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop)
    (E : ExclusionSet) (h : ¬ sig) : ¬ FalsifyA M w sig E := by
  rintro ⟨⟨_, hs⟩, _, _⟩
  exact h hs

/-! ## 阶段三：可分解性——机械动作的核对清单 -/

/-- **核对单分解（W1，机械动作核心）**：判伪判定等价于四个可独立核对
条目的合取——穿越、显著性、两项排除。2027 年数据到达后逐项代入，
全部通过即触发证伪，任何一项不通过即维持原状。 -/
theorem falsifyA_iff (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop)
    (E : ExclusionSet) :
    FalsifyA M w sig E ↔ DownCrossN M w ∧ sig ∧ E.noIDE ∧ E.noMG :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩,
   fun ⟨hN, hs, hIDE, hMG⟩ => ⟨⟨hN, hs⟩, hIDE, hMG⟩⟩

/-- **显著性等价传递（W1）**：显著性判定等价替换不改变判伪结论——
数据组合或重建方法的等价改写不触发也不消除证伪。 -/
theorem falsifyA_congr_sig (M : CosmicTimeMap) (w : ℝ → ℝ) (sig sig' : Prop)
    (E : ExclusionSet) (h : sig ↔ sig') :
    FalsifyA M w sig E ↔ FalsifyA M w sig' E := by
  constructor
  · rintro ⟨⟨hN, hs⟩, hE⟩
    exact ⟨⟨hN, h.mp hs⟩, hE⟩
  · rintro ⟨⟨hN, hs⟩, hE⟩
    exact ⟨⟨hN, h.mpr hs⟩, hE⟩

/-- **显著性单调（W1）**：更强的显著性判定蕴含更弱的——用更严的
统计口径触发证伪，则较宽口径下证伪自动成立。 -/
theorem falsifyA_mono_sig (M : CosmicTimeMap) (w : ℝ → ℝ) (sig sig' : Prop)
    (E : ExclusionSet) (h : sig' → sig)
    (hf : FalsifyA M w sig' E) : FalsifyA M w sig E := by
  obtain ⟨⟨hN, hs⟩, hE⟩ := hf
  exact ⟨⟨hN, h hs⟩, hE⟩

/-! ## 阶段四：重参数化稳定性 -/

/-- **重参数化稳定（W1）**：加粗步序上判伪触发蕴含原步序上判伪触发
——核对单的结论不依赖「一步」的粗细选择（反向不成立，加粗的像更稀）。 -/
theorem falsifyA_of_reparam (M : CosmicTimeMap) (f : ℕ → ℕ)
    (hf : StrictMono f) (hcofinal : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < f N)
    (w : ℝ → ℝ) (sig : Prop) (E : ExclusionSet)
    (h : FalsifyA (reparam M f hf hcofinal) w sig E) : FalsifyA M w sig E := by
  obtain ⟨⟨hN, hs⟩, hE⟩ := h
  exact ⟨⟨downCrossN_of_reparam M f hf hcofinal w hN, hs⟩, hE⟩

/-! ## 阶段五：反例——穿越数据本身永远不够 -/

/-- **反例（W1，诚实边界）**：存在映射、读数与排除集，使得 N 侧下穿
成立、显著性为真（取 True 为占位），但判伪不触发——因为排除集的
IDE 项为假。含义：穿越数据本身永远不构成证伪，排除清单是判伪的
实质组成部分。 -/
theorem exists_crossing_not_falsifyA :
    ∃ (M : CosmicTimeMap) (w : ℝ → ℝ) (E : ExclusionSet),
      DownCrossN M w ∧ ¬ FalsifyA M w True E := by
  refine ⟨⟨fun N => (N : ℝ), fun a b h => by
            show (a : ℝ) < (b : ℝ)
            exact_mod_cast h,
            fun t₀ => exists_nat_gt t₀⟩,
          fun t => 1 - 3 * t,
          ⟨False, True, True, True, True, True, True⟩, ?_, ?_⟩
  · refine ⟨0, 1, by decide, ?_, ?_⟩
    · simp only [nReading, Function.comp_apply]
      norm_num
    · simp only [nReading, Function.comp_apply]
      norm_num
  · rintro ⟨_, hE, _⟩
    exact hE

end CSQIT.Falsification
