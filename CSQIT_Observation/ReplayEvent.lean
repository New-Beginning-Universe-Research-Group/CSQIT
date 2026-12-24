/- ================================================================================
CSQIT — 观测与因果接口（一）：回放事件定理——屏幕为什么造不出宇宙
文件: CSQIT_Observation/ReplayEvent.lean
日期: 2026-12-24

================================================================================
定位与动机
================================================================================

用户判读（2026-12-24 晚，预言账本 P-09 候选备注）：
  · 「实在性 = 因果自洽 + 可干预回话」——宇宙级屏幕若把此刻抵达地球的
    光原样重发，它复刻的只是「抵达时的振幅样子」，复刻不了因果结构：
    真光子的因果过去里有 138 亿年的光锥历史，屏幕光子的因果过去里
    只有那块屏幕。
  · 「屏幕只能重放已收到的光，真宇宙持续发货。」

本文件把这条判读落成 W1 定理（纯序结构 + Mathlib，零物理假设）：

  1. `IsReplayEvent`：回放事件——因果过去含于固定有限清单 `S` 的事件。
     屏幕的「已收到的光」= 有限清单；回放事件的全部因果来源都装在清单里。
  2. `replay_entropy_bound`（定理 C1）：回放事件的因果熵有界：≤ |S|。
  3. `chain_entropy_ge`：严格递增链上第 i 个事件的因果熵 ≥ i——
     真信源的标志：熵沿链无界增长（复用 ScaleEntropy 桥 1）。
  4. `replay_chain_length_bound`（合成判读）：全部为回放事件的链，
     长度 ≤ |S| + 1——固定清单的信源不能产生任意长的因果链。
  5. ℕ 型模型中的精确版：`natModel_replay_bound`（回放事件层级 ≤ |S|）、
     `natModel_top_not_replay`（清单装不下整条链时，链顶必非回放事件）。

物理诠释（W3，不构成定理）：屏幕 = 有限清单 S；真宇宙 = 持续延长的
严格递增链。回放事件的熵被清单锁死，真信源的熵沿链严格增长——
「实在性 = 持续发货」的因果熵版。与 P-09 咬合：直接调用
`causalEntropy_strictMono`（P-09 的结构判据）。

诚实边界：本文件证明的是序结构与熵的数学性质；「温度 = 因果熵」
「频率 = 钟速」的物理对应仍是 W2/W3，P-09 两道关口不动。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic
import CSQIT_ScaleEntropy.ScaleEntropy

namespace CSQIT.Observation

open CSQIT.ScaleEntropy

variable {M : Type*} [Preorder M] [Fintype M]

/-! ## 1. 回放事件的定义 -/

/-- **回放事件**：因果过去含于固定有限清单 `S` 的事件。

物理判读（W3）：「宇宙级屏幕」只能重放它已收到的光——回放事件的
全部因果来源都装在清单里；清单之外它给不出任何因果来源。 -/
def IsReplayEvent (S : Finset M) (x : M) : Prop :=
  causalPast x ⊆ S

/-! ## 2. 定理 C1：回放事件的因果熵有界 -/

/-- **定理 C1（W1）**：回放事件的因果熵有界：`causalEntropy x ≤ S.card`。

屏幕能重放的事件，其因果过去至多装满整个清单——熵被清单锁死。 -/
theorem replay_entropy_bound {S : Finset M} {x : M} (h : IsReplayEvent S x) :
    causalEntropy x ≤ S.card :=
  Finset.card_le_card h

/-! ## 3. 真信源：熵沿严格递增链无界增长 -/

/-- **链上熵下界（W1）**：严格递增链的第 `i` 个事件，因果熵 ≥ `i`。

真信源的标志：沿链每走一步，因果过去严格变大（ScaleEntropy 桥 1），
熵一路严格增长、不受任何有限清单约束。 -/
theorem chain_entropy_ge (c : ℕ → M) (hc : ∀ i j, i < j → c i < c j) (i : ℕ) :
    i ≤ causalEntropy (c i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : causalEntropy (c n) < causalEntropy (c (n + 1)) :=
      causalEntropy_strictMono (hc n (n + 1) (Nat.lt_succ_self n))
    omega

/-! ## 4. 合成判读：回放链长受清单约束 -/

/-- **合成判读（W1）**：全部为回放事件的链，长度受清单约束：
    链上第 `i` 个事件的熵 ≥ `i`（真信源侧），而回放事件的熵 ≤ `|S|`
    （清单侧），故 `i ≤ |S|`——固定有限清单的信源不能产生任意长的
    严格递增因果链。

    **「屏幕只能重放已收到的光，真宇宙持续发货」的因果熵版。** -/
theorem replay_chain_length_bound (S : Finset M) (c : ℕ → M)
    (hc : ∀ i j, i < j → c i < c j)
    (hreplay : ∀ i, IsReplayEvent S (c i)) (i : ℕ) : i ≤ S.card := by
  have h1 := chain_entropy_ge c hc i
  have h2 := replay_entropy_bound (hreplay i)
  omega

/-! ## 5. ℕ 型模型中的精确版 -/

section NatModel

variable {N : ℕ}

/-- **定理 C2（W1，ℕ 型模型）**：回放事件在 ℕ 型层级模型中有界：
    若事件 `k` 是清单 `S` 的回放，则 `k.val ≤ S.card`。

    结合 `causalEntropy_eq_layer`（熵 = 层级指标）：层级本身被清单锁死。 -/
theorem natModel_replay_bound (S : Finset (Fin (N + 1))) {k : Fin (N + 1)}
    (h : IsReplayEvent S k) : k.val ≤ S.card := by
  have h1 := replay_entropy_bound (M := Fin (N + 1)) h
  have h2 : causalEntropy k = k.val := causalEntropy_eq_layer (N := N) k
  omega

/-- **定理 C3（W1，对照）**：真信源超出清单：只要清单装不下整条链
    （`S.card < N`），链顶就不是回放事件——屏幕给不出链顶的因果来源。 -/
theorem natModel_top_not_replay (S : Finset (Fin (N + 1))) (hS : S.card < N) :
    ¬ IsReplayEvent S (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) := by
  intro h
  have h1 : N ≤ S.card := natModel_replay_bound (N := N) S h
  omega

end NatModel

end CSQIT.Observation
