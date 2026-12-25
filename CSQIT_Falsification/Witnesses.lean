/-
  正例见证（2026-12-25）：判伪核对单的可满足性见证。

  目标：FalsifyA / FalsifyB 的字段是任意命题，核对单并非真空——
  四项（口径 A）或七项（口径 B）条件齐备时口径确实触发。核验报告
  （2026-12-25 用户侧第二轮独立核验）建议补此见证，与既有的负例
  （exists_crossing_not_falsifyA）配对：正例证明口径可满足，负例证明
  条件缺一不可。

  分档（诚实边界）：
  · 构造与触发：W1——纯逻辑与显式构造。
  · 物理内容：W3——读数 w t = 1 − 3t 与显著性取 True 均为占位构造，
    不对应任何真实数据侧断言；排除集七项全真同样只是占位。

  零新增 axiom、零 sorry；公理审计仅标准三公理或更少。
-/
import CSQIT_Falsification.Checklist
import CSQIT_CosmicTime.Witness

namespace CSQIT.Falsification

open CSQIT.CosmicTime

/-- **下穿见证（W1）**：恒等映射下，读数在 N=0 高于 −1、N=1 低于 −1
——下穿判定成立。 -/
theorem downCrossN_idMap (w : ℝ → ℝ) (h₀ : w (idMap.t 0) > -1)
    (h₁ : w (idMap.t 1) < -1) : DownCrossN idMap w :=
  ⟨0, 1, by decide, h₀, h₁⟩

/-- **口径 A 正例（W1）**：存在映射、读数与排除集使口径 A 判伪触发。
构造：恒等映射、读数 w t = 1 − 3t（N=0 读 1 > −1，N=1 读 −2 < −1，
下穿成立）、显著性取 True、排除集七项全真。含义：核对单可满足，
其不可满足性只能来自条件缺失，不是定义空洞。 -/
theorem exists_falsifyA :
    ∃ (M : CosmicTimeMap) (w : ℝ → ℝ) (E : ExclusionSet),
      FalsifyA M w True E := by
  refine ⟨idMap, fun t => 1 - 3 * t,
    ⟨True, True, True, True, True, True, True⟩,
    ⟨?_, True.intro, True.intro⟩⟩
  refine ⟨downCrossN_idMap _ ?_ ?_, True.intro⟩
  · simp only [idMap_t]
    norm_num
  · simp only [idMap_t]
    norm_num

/-- **口径 B 正例（W1）**：存在映射、读数与排除集使最严口径 B 判伪
触发——同一构造，七项排除全真。含义：最严口径同样可满足，B 与 A
的差别只在排除清单的宽度，不在可满足性。 -/
theorem exists_falsifyB :
    ∃ (M : CosmicTimeMap) (w : ℝ → ℝ) (E : ExclusionSet),
      FalsifyB M w True E := by
  refine ⟨idMap, fun t => 1 - 3 * t,
    ⟨True, True, True, True, True, True, True⟩,
    ⟨?_, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro⟩⟩
  refine ⟨downCrossN_idMap _ ?_ ?_, True.intro⟩
  · simp only [idMap_t]
    norm_num
  · simp only [idMap_t]
    norm_num

end CSQIT.Falsification
