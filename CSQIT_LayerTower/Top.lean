/-
================================================================================
CSQIT-LayerTower · Top
模块: CSQIT_LayerTower.Top
见证塔（witness tower）：塔顶的存在性、序唯一性、无不动点、无自生成，
以及“引力”作为 C 档公设接口的精确形式与自由度。

纪律：零新增 `axiom`、零 `sorry`；不改 CSQIT_W1 / CSQIT_Enhanced。

档位：
  · B 档：新增定义（见证塔、可加势接口）+ 机检定理。
  · A 档：直接复用 G23（`no_surjective_self_pi`）、G39a、G34e。
  · C 档：引力语义本身；本文件只给接口，不给语义定理。
================================================================================ -/

import CSQIT_LayerTower.Tower
import CSQIT_V1Bridge.CausalSetWitness
import CSQIT_V1Bridge.LayerWitness
import CSQIT_V1Bridge.OperadImpossibility

namespace CSQIT_LayerTower

open CSQIT_W1.Foundation

noncomputable section

/-! ============================================================================
   §1. 全域塔与见证塔（B 档）
   ============================================================================ -/

/-- 全域塔：每层都取整个载体。这是“最粗”的合法分层。 -/
def univTower (M C : Type*) [A : AxiomA M C] (ι : Type*) [LinearOrder ι] [Nonempty C] :
    RuleTower M C ι where
  carrier := fun _ => Set.univ
  monotone_carrier := by
    intro a b _ x _
    exact Set.mem_univ x
  closed_compose := by
    intro i a _ b _
    exact Set.mem_univ (A.compose a b)
  nonempty_layer := fun _ => Set.univ_nonempty

/-- 见证塔：环境模型取 `witnessAxiomA`（`a ∘ b = a + b + 1`），索引取 `ℕ`。
    这是一个**非平凡**的塔：无右单位元、有 `AxiomC`、有无穷多层。 -/
abbrev witnessTower : RuleTower ℕ ℕ ℕ := univTower ℕ ℕ ℕ

instance witnessTowerTopNontrivial : Nontrivial (topType witnessTower) where
  exists_pair_ne :=
    ⟨⟨0, by simp only [top, Set.mem_iUnion]; exact ⟨0, Set.mem_univ _⟩⟩,
     ⟨1, by simp only [top, Set.mem_iUnion]; exact ⟨0, Set.mem_univ _⟩⟩, by
      intro h
      have h' : (0 : ℕ) = 1 := congrArg (fun z : topType witnessTower => z.1) h
      omega⟩

/-! ============================================================================
   §2. 塔顶不是自指实体（A 档）
   ============================================================================ -/

/-- **A 档（复用 G2 的见证 `a+b+1`）**：见证塔的顶**没有**不动点。
    证明了什么：`α ∘ α = α` 在塔顶不可满足；“塔顶 = 自指不动点”不是普遍事实。
    不证明什么：其它塔顶可能有不动点（`addModel` 的 0 即一例）。 -/
theorem witnessTower_top_no_fixed_point :
    ¬ ∃ x : topType witnessTower, (topAxiomA witnessTower).compose x x = x := by
  rintro ⟨x, hx⟩
  have h : x.1 + x.1 + 1 = x.1 :=
    congrArg (fun z : topType witnessTower => z.1) hx
  omega

/-- **A 档（复用 G23 `no_surjective_self_pi`）**：见证塔顶不存在自生成满射
    `Φ : Top → (Top → Top)`。
    证明了什么：塔顶上的“操作作用于自身且满射”按字面为假。
    不证明什么：非满射/弱化的自生成语义（那只能进诠释层，C 档）。 -/
theorem witnessTower_top_no_self_generation :
    ¬ ∃ Φ : topType witnessTower → (topType witnessTower → topType witnessTower),
        Function.Surjective Φ :=
  CSQIT_V1Bridge.no_surjective_self_pi

/-! ============================================================================
   §3. 见证塔顶的因果序：存在且唯一（A 档，复用 G39a/G34e）
   ============================================================================ -/

/-- 顶内一步可达的算术刻画：`x ≺ y ⟺ x < y`。 -/
theorem witnessTower_top_reach_iff (x y : topType witnessTower) :
    CSQIT_V1Bridge.oneStepReach (topAxiomA witnessTower) x y ↔ x.1 < y.1 := by
  constructor
  · rintro ⟨γ, hγ, _⟩
    have h : y.1 = x.1 + γ.1 + 1 :=
      congrArg (fun z : topType witnessTower => z.1) hγ
    omega
  · intro hlt
    refine ⟨⟨y.1 - x.1 - 1, by
        simp only [top, Set.mem_iUnion]
        exact ⟨0, Set.mem_univ _⟩⟩, ?_, ?_⟩
    · apply Subtype.ext
      show y.1 = x.1 + (y.1 - x.1 - 1) + 1
      omega
    · intro hxy
      have h' : y.1 = x.1 :=
        congrArg (fun z : topType witnessTower => z.1) hxy
      omega

theorem witnessTower_top_reach_total (x y : topType witnessTower) (h : x ≠ y) :
    CSQIT_V1Bridge.oneStepReach (topAxiomA witnessTower) x y ∨
    CSQIT_V1Bridge.oneStepReach (topAxiomA witnessTower) y x := by
  rw [witnessTower_top_reach_iff x y, witnessTower_top_reach_iff y x]
  have h' : x.1 ≠ y.1 := fun hh => h (Subtype.ext hh)
  omega

theorem witnessTower_top_no_right_id :
    ∀ x y : topType witnessTower, (topAxiomA witnessTower).compose x y ≠ x := by
  intro x y h
  have h' : x.1 + y.1 + 1 = x.1 :=
    congrArg (fun z : topType witnessTower => z.1) h
  omega

/-- **A 档（复用 G34e）**：见证塔顶的相容严格偏序**唯一**，且必等于 ρ。
    证明了什么：在见证塔上，“层序唯一”不是空话——可精确算出。
    不证明什么：一般 AxiomC 塔顶的唯一性（那要 `ρ` 全序，见 G34d）。 -/
theorem witnessTower_top_order_unique :
    ∀ r : topType witnessTower → topType witnessTower → Prop,
      Compatible (topAxiomA witnessTower) r →
      ∀ x y, r x y ↔ CSQIT_V1Bridge.oneStepReach (topAxiomA witnessTower) x y := by
  intro r hc x y
  exact (CSQIT_V1Bridge.causal_order_unique_iff_reach_total
      (topAxiomA witnessTower) witnessTower_top_no_right_id).mpr
      witnessTower_top_reach_total r hc.1 hc.2.1 hc.2.2 x y

/-- **A 档（复用 G39b）**：见证塔顶存在相容严格偏序。 -/
theorem witnessTower_top_has_order :
    ∃ r : topType witnessTower → topType witnessTower → Prop,
      Compatible (topAxiomA witnessTower) r := by
  rw [top_has_order_iff]
  intro x hx
  have hpow : CSQIT_V1Bridge.witnessAxiomC.amplitude x.1 =
      CSQIT_V1Bridge.witnessAxiomC.amplitude 0 ^ (x.1 + 1) :=
    CSQIT_V1Bridge.amplitude_eq_pow_of_witness_compose
      (A := CSQIT_V1Bridge.witnessAxiomA) (by intro a b; rfl)
      CSQIT_V1Bridge.witnessAxiomC x.1
  have hx' : CSQIT_V1Bridge.witnessAxiomC.amplitude x.1 = 1 := hx
  exact CSQIT_V1Bridge.witness_not_root
    ⟨x.1 + 1, by omega, by rw [← hpow]; exact hx'⟩

/-! ============================================================================
   §4. “引力”接口已迁出本文件

   “引力 = 加性势”的 C 档公设接口现在是**参数化**的（不绑定载体），
   见 `CSQIT_LayerTower.Potential`：
     · `AdditivePotential M C`（任意 `AxiomA` 模型上的加性势）；
     · 零势 / 缩放 / 生成集决定 / 自由度恰为一 / `no_determiner` 边界。
================================================================================ -/


end

end CSQIT_LayerTower
