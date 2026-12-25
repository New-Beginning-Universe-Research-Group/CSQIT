/-
  N↔宇宙时映射（2026-12-25）：P-01 判伪口径可执行化的形式化面。

  目标：预言账本 P-01 的判伪口径 A/B 均以「N↔宇宙时映射成立」为前提，
  然后「w_DE 本体穿越 −1 达 5σ」触发证伪。本模块不声称导出该映射
  （映射的存在性与具体形状是理论主张，W3），而是形式化映射必须满足的
  结构条件，并证明：在这些条件下，判伪口径在 N 侧与宇宙时侧等价——
  口径从「并行」变为「可执行」，且穿越判定不依赖映射的具体形状，
  只依赖单调性。

  分档（诚实边界）：
  · 结构定义与像集性质：W1——严格单调与无上界的直接推论。
  · 穿越等价与判伪等价：W1——在 CosmicTimeMap 显式假设下的条件性结论。
  · 映射假设本身（严格单调、无上界）：W2——显式假设字段，不是定理。
  · 映射的存在性、具体形状、w_DE 的物理内容、5σ 的统计含义：W3，
    本模块不声称。5σ 显著性只作为任意命题参数进入（数据侧事实）。

  对应账本口径：
  · 口径 A（较宽）：排除 IDE 与 MG 解释 + 映射成立 + 穿越 5σ ⇒ 证伪。
  · 口径 B（最严）：排除一切非幽灵机制解释 + 映射成立 + 穿越 5σ ⇒ 证伪。
  本模块对 A/B 一视同仁：两口径共享同一「映射成立」前提与同一穿越判定，
  差异仅在数据侧需排除的解释清单（属账本记录，不进入形式化）。

  零新增 axiom、零 sorry；公理审计仅标准三公理或更少。
-/
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Basic

namespace CSQIT.CosmicTime

/-! ## 阶段一：映射结构与像集性质 -/

/-- **宇宙时映射（W2 假设载体）**：从因果步序 ℕ 到宇宙时 ℝ 的读数。

物理诠释（W3）：N 是理论的离散因果步，宇宙时是宇宙学标准时；映射把
每一步因果攀爬对应到一段宇宙时间。映射的存在与形状是理论主张，本结构
只固定其必须满足的两条结构条件（均为显式假设，W2）：
· 严格单调：因果步不回退，宇宙时不倒流；
· 无上界：任何测量纪元都落在像的上方覆盖之内。 -/
structure CosmicTimeMap where
  /-- 宇宙时读数：第 N 步因果事件对应的宇宙时。 -/
  t : ℕ → ℝ
  /-- **W2 假设**：严格单调递增。 -/
  mono : StrictMono t
  /-- **W2 假设**：无上界——任何实时刻之后都有因果步。 -/
  unbounded : ∀ t₀ : ℝ, ∃ N : ℕ, t₀ < t N

/-- **像集无上界（W1）**：映射的像在 ℝ 中没有上确界。 -/
theorem range_not_bddAbove (M : CosmicTimeMap) : ¬ BddAbove (Set.range M.t) := by
  refine not_bddAbove_iff.mpr fun x => ?_
  obtain ⟨N, hN⟩ := M.unbounded x
  exact ⟨M.t N, Set.mem_range_self N, hN⟩

/-- **像集无最大元（W1）**：不存在「最后的因果步」。 -/
theorem image_no_max (M : CosmicTimeMap) : ¬ ∃ N : ℕ, ∀ N' : ℕ, M.t N' ≤ M.t N := by
  rintro ⟨N, hN⟩
  obtain ⟨N₀, hN₀⟩ := M.unbounded (M.t N)
  exact lt_irrefl (M.t N) (lt_of_lt_of_le hN₀ (hN N₀))

/-- **序反射（W1）**：宇宙时序与因果步序在像上完全一致——
穿越判定可以自由地在两侧之间搬运。 -/
theorem t_lt_iff_lt (M : CosmicTimeMap) {x y : ℕ} : M.t x < M.t y ↔ x < y :=
  M.mono.lt_iff_lt

/-- **单射（W1）**：不同因果步对应不同宇宙时。 -/
theorem t_injective (M : CosmicTimeMap) : Function.Injective M.t :=
  M.mono.injective

/-! ## 阶段二：N 侧读数与「低于 −1」判定的等价 -/

/-- **N 侧读数（W1 定义）**：宇宙时上的状态方程读数 w 经映射拉回到
因果步序上。w 本身是任意函数——其物理内容（w_DE 的宇宙学拟合）属
数据侧，不进入形式化。 -/
def nReading (M : CosmicTimeMap) (w : ℝ → ℝ) : ℕ → ℝ := w ∘ M.t

/-- **低于判定的像内化（W1）**：N 侧读到低于 −1，宇宙时侧必有点低于 −1。 -/
theorem belowR_of_belowN (M : CosmicTimeMap) (w : ℝ → ℝ)
    (h : ∃ N : ℕ, nReading M w N < -1) : ∃ t : ℝ, w t < -1 := by
  obtain ⟨N, hN⟩ := h
  exact ⟨M.t N, hN⟩

/-- **低于判定的精确等价（W1）**：N 侧低于 −1 ⟺ 宇宙时侧在映射像内
低于 −1。注意反向需要「像内」限定：映射不必满，像外的宇宙时点 N 侧
看不见——这正是判伪口径必须先约定映射的原因。 -/
theorem belowN_iff_belowR_image (M : CosmicTimeMap) (w : ℝ → ℝ) :
    (∃ N : ℕ, nReading M w N < -1) ↔ (∃ t ∈ Set.range M.t, w t < -1) := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨M.t N, Set.mem_range_self N, hN⟩
  · rintro ⟨t, ht, hw⟩
    obtain ⟨N, rfl⟩ := ht
    exact ⟨N, hw⟩

/-! ## 阶段三：穿越判定的两侧等价 -/

/-- **N 侧下穿（W1 定义）**：存在 N₁ < N₂，读数从 −1 上方落到 −1 下方。
「穿越 −1」取严格两侧（>−1 与 <−1）；等号情形属数据侧测量口径。 -/
def DownCrossN (M : CosmicTimeMap) (w : ℝ → ℝ) : Prop :=
  ∃ N₁ N₂ : ℕ, N₁ < N₂ ∧ nReading M w N₁ > -1 ∧ nReading M w N₂ < -1

/-- **宇宙时侧下穿（W1 定义）**：存在像内两点 t₁ < t₂，读数下穿 −1。
注意：两点只要求落在像内，不要求知道具体是哪两步——判定独立于
「步数」这一表述方式。 -/
def DownCrossR (M : CosmicTimeMap) (w : ℝ → ℝ) : Prop :=
  ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ t₁ ∈ Set.range M.t ∧ t₂ ∈ Set.range M.t ∧
    w t₁ > -1 ∧ w t₂ < -1

/-- **下穿传递 N→R（W1）**：N 侧下穿 ⇒ 宇宙时侧下穿。 -/
theorem downCrossR_of_downCrossN (M : CosmicTimeMap) (w : ℝ → ℝ)
    (h : DownCrossN M w) : DownCrossR M w := by
  obtain ⟨N₁, N₂, hlt, h₁, h₂⟩ := h
  refine ⟨M.t N₁, M.t N₂, M.mono.lt_iff_lt.mpr hlt,
    Set.mem_range_self N₁, Set.mem_range_self N₂, h₁, h₂⟩

/-- **下穿传递 R→N（W1）**：宇宙时侧下穿 ⇒ N 侧下穿。关键一步：
像内两点 t₁ < t₂ 必对应 N₁ < N₂——若步序倒置，严格单调给出宇宙时
倒流，矛盾。穿越判定因此不依赖映射的具体形状，只依赖单调性。 -/
theorem downCrossN_of_downCrossR (M : CosmicTimeMap) (w : ℝ → ℝ)
    (h : DownCrossR M w) : DownCrossN M w := by
  obtain ⟨t₁, t₂, hlt, h₁, h₂, hw₁, hw₂⟩ := h
  obtain ⟨N₁, rfl⟩ := h₁
  obtain ⟨N₂, rfl⟩ := h₂
  have hNlt : N₁ < N₂ := by
    by_contra hcon
    have hle : N₂ ≤ N₁ := not_lt.mp hcon
    have hmono : M.t N₂ ≤ M.t N₁ := by
      rcases lt_or_eq_of_le hle with h | h
      · exact le_of_lt (M.mono h)
      · exact h ▸ le_refl _
    exact absurd hlt (not_lt.mpr hmono)
  exact ⟨N₁, N₂, hNlt, hw₁, hw₂⟩

/-- **下穿等价（W1，核心）**：判伪口径的「穿越 −1」在 N 侧与宇宙时侧
等价。口径由此从「并行」变为「可执行」：数据侧在宇宙时上测得下穿，
即可在 N 侧记账；反之亦然。 -/
theorem downCross_iff (M : CosmicTimeMap) (w : ℝ → ℝ) :
    DownCrossR M w ↔ DownCrossN M w :=
  ⟨downCrossN_of_downCrossR M w, downCrossR_of_downCrossN M w⟩

/-! ## 阶段四：判伪口径的两侧等价 -/

/-- **判伪口径·N 侧（W1 定义）**：下穿成立且数据侧显著性判定 sig 成立。
5σ 阈值的统计内容属数据侧事实（W3），本模块只把它作为任意命题参数——
口径 A 与口径 B 的差异（需排除的解释清单）同样属账本记录，不进入形式化。 -/
def FalsifiedN (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop) : Prop :=
  DownCrossN M w ∧ sig

/-- **判伪口径·宇宙时侧（W1 定义）**：同上，穿越判定取宇宙时侧表述。 -/
def FalsifiedR (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop) : Prop :=
  DownCrossR M w ∧ sig

/-- **判伪等价（W1，口径可执行化）**：在映射结构条件下，判伪口径在
两侧等价——显著性判定 sig 依附于穿越事件本身，不依附于时间参数化。
至此口径 A/B 的「N↔宇宙时映射成立」前提有了精确的形式化含义：
存在满足 CosmicTimeMap 结构条件的映射。 -/
theorem falsified_iff (M : CosmicTimeMap) (w : ℝ → ℝ) (sig : Prop) :
    FalsifiedR M w sig ↔ FalsifiedN M w sig :=
  ⟨fun ⟨h, s⟩ => ⟨downCrossN_of_downCrossR M w h, s⟩,
   fun ⟨h, s⟩ => ⟨downCrossR_of_downCrossN M w h, s⟩⟩

/-! ## 阶段五：重参数化不变性 -/

/-- **重参数化（W1 构造）**：沿严格单调且共尾的步序加粗 f 重排因果步，
仍满足映射结构条件。物理诠释（W3）：判定不依赖「一步」的粗细选择。 -/
def reparam (M : CosmicTimeMap) (f : ℕ → ℕ)
    (hf : StrictMono f) (hcofinal : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < f N) : CosmicTimeMap where
  t := M.t ∘ f
  mono := M.mono.comp hf
  unbounded := by
    intro t₀
    obtain ⟨N₀, hN₀⟩ := M.unbounded t₀
    obtain ⟨N, hN⟩ := hcofinal N₀
    exact ⟨N, lt_trans hN₀ (M.mono hN)⟩

/-- **重参数化下的读数（W1）**：加粗后的 N 侧读数是原读数沿 f 的限制。 -/
theorem nReading_reparam (M : CosmicTimeMap) (f : ℕ → ℕ)
    (hf : StrictMono f) (hcofinal : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < f N) (w : ℝ → ℝ) :
    nReading (reparam M f hf hcofinal) w = nReading M w ∘ f := rfl

/-- **下穿在重参数化下传递（W1）**：加粗步序上测得下穿 ⇒ 原步序上
下穿成立。反向不成立（加粗的像更稀），故判定取最细可用步序——
诚实边界：本模块不声称反向。 -/
theorem downCrossN_of_reparam (M : CosmicTimeMap) (f : ℕ → ℕ)
    (hf : StrictMono f) (hcofinal : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ < f N) (w : ℝ → ℝ)
    (h : DownCrossN (reparam M f hf hcofinal) w) : DownCrossN M w := by
  obtain ⟨N₁, N₂, hlt, h₁, h₂⟩ := h
  refine ⟨f N₁, f N₂, hf hlt, ?_, ?_⟩
  · exact h₁
  · exact h₂

/-- **纪元覆盖（W1）**：任何实时刻之后都有因果步——测量纪元必然落在
映射的覆盖之内（unbounded 假设的直接重述，供口径执行时引用）。 -/
theorem covers_epoch (M : CosmicTimeMap) (t₀ : ℝ) : ∃ N : ℕ, t₀ < M.t N :=
  M.unbounded t₀

end CSQIT.CosmicTime
