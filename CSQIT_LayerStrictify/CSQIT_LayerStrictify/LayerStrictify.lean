import Init
import Init.Omega

/-! ============================================================================
   分层读法严格化：对称层「全局」vs 尺度层「分层」的严格二分（W1 实验层）
   ============================================================================

   来源：用户 2027-01-01 拍板的分层读法——「对称层是基底是强约束，是全局的；
   尺度层是上层建筑，是群聚的，是在各个层级上分别的」。本模块把主会话
   承诺的五件硬活落成 Lean 命题（零外部依赖、零新增公理、零 sorry；
   仅用 Lean 核心库 Init）。

   五件硬活：
   ① 对称函数置换不变性——「全局」的严格版：
      基底 {2,3,5,7} 的初等对称函数 e₁..e₄ 在任意基底置换下不变
      （一般换位引理 + 全部 24 个排列的数值验证）。
   ② 对称函数族 {17,101,247,289,137} 与 42 互素——逐个证明。
   ③ 商家族 {20,10,5,4} 的纯 {2,5} 平面性——每个商整除 2²·5=20，
      且 3、7 不整除任何商。
   ④ 210 铰链唯一性——对称函数族 {17,101,247,289,137,210} 中
      被 42 整除的恰有 210 一个。
   ⑤ 商的非不变性——交换基底元素 2 与 5，商公式 p₁²·p₃ 从 20 变 50，
      而对称函数不变：与①对照构成「全局 vs 分层」的严格二分。

   附带（同轮委托）：
   §6 21/42 家族：105 入列后全家族最大公约数从 42 掉到 21；
      21 家族判据（gcd = 21 ⟺ 21 ∣ x）；21 = 3×7 出身与 210 = 21×10 劈分。
   §7 「5 当循环」模 5 相容性检查（只评估不升格）：
      5 整除 210/420/840；商链 42→84→168（×2 递推）在模 5 下
      恰走 2 的幂循环 2,4,3,(1)——相容性事实为 W1，
      「5 当循环」读法本身仍为 W3 候选。
   §8 分层可变性原理的最小机检面：二分合取定理；
      「底层法则随时间不变」的时间维度未形式化，如实标缺口。

   层级：全部为 W1（Nat 上的纯算术）。
   物理读法（全局强约束、上层建筑、5 当循环、分层可变性）
   不在本模块证明，属 W3 诠释，不升格。
   -/

namespace CSQIT.LayerStrictify

/-! #### §0 对称函数定义 -/

/-- 初等对称函数 e₁（和）。 -/
def e1 (a b c d : Nat) : Nat := a + b + c + d

/-- 初等对称函数 e₂（两两乘积之和）。 -/
def e2 (a b c d : Nat) : Nat := a*b + a*c + a*d + b*c + b*d + c*d

/-- 初等对称函数 e₃（三三乘积之和）。 -/
def e3 (a b c d : Nat) : Nat := a*b*c + a*b*d + a*c*d + b*c*d

/-- 初等对称函数 e₄（全乘积）。 -/
def e4 (a b c d : Nat) : Nat := a*b*c*d

/-! #### §1 硬活①：置换不变性——「全局」的严格版 -/

/-- e₁ 在交换前两个元素下不变（线性，omega 可判）。 -/
theorem e1_swap12 (a b c d : Nat) : e1 a b c d = e1 b a c d := by
  show a + b + c + d = b + a + c + d
  omega

/-- e₂ 在交换前两个元素下不变。 -/
theorem e2_swap12 (a b c d : Nat) : e2 a b c d = e2 b a c d := by
  show a*b + a*c + a*d + b*c + b*d + c*d = b*a + b*c + b*d + a*c + a*d + c*d
  rw [Nat.mul_comm b a]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- e₃ 在交换前两个元素下不变。 -/
theorem e3_swap12 (a b c d : Nat) : e3 a b c d = e3 b a c d := by
  show a*b*c + a*b*d + a*c*d + b*c*d = b*a*c + b*a*d + b*c*d + a*c*d
  rw [Nat.mul_comm a b]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- e₄ 在交换前两个元素下不变。 -/
theorem e4_swap12 (a b c d : Nat) : e4 a b c d = e4 b a c d := by
  simp only [e4, Nat.mul_comm]

/-- 基底 {2,3,5,7} 的全部 24 个排列下，e₁=17、e₂=101、e₃=247、e₄=210 不变。
    （S₄ 由换位生成；一般换位引理已证，此处对具体基底做完备数值验证，
    逐排列 decide。） -/
theorem sym_perm_1 : e1 2 3 5 7 = 17 ∧ e2 2 3 5 7 = 101 ∧ e3 2 3 5 7 = 247 ∧ e4 2 3 5 7 = 210 := by decide
theorem sym_perm_2 : e1 2 3 7 5 = 17 ∧ e2 2 3 7 5 = 101 ∧ e3 2 3 7 5 = 247 ∧ e4 2 3 7 5 = 210 := by decide
theorem sym_perm_3 : e1 2 5 3 7 = 17 ∧ e2 2 5 3 7 = 101 ∧ e3 2 5 3 7 = 247 ∧ e4 2 5 3 7 = 210 := by decide
theorem sym_perm_4 : e1 2 5 7 3 = 17 ∧ e2 2 5 7 3 = 101 ∧ e3 2 5 7 3 = 247 ∧ e4 2 5 7 3 = 210 := by decide
theorem sym_perm_5 : e1 2 7 3 5 = 17 ∧ e2 2 7 3 5 = 101 ∧ e3 2 7 3 5 = 247 ∧ e4 2 7 3 5 = 210 := by decide
theorem sym_perm_6 : e1 2 7 5 3 = 17 ∧ e2 2 7 5 3 = 101 ∧ e3 2 7 5 3 = 247 ∧ e4 2 7 5 3 = 210 := by decide
theorem sym_perm_7 : e1 3 2 5 7 = 17 ∧ e2 3 2 5 7 = 101 ∧ e3 3 2 5 7 = 247 ∧ e4 3 2 5 7 = 210 := by decide
theorem sym_perm_8 : e1 3 2 7 5 = 17 ∧ e2 3 2 7 5 = 101 ∧ e3 3 2 7 5 = 247 ∧ e4 3 2 7 5 = 210 := by decide
theorem sym_perm_9 : e1 3 5 2 7 = 17 ∧ e2 3 5 2 7 = 101 ∧ e3 3 5 2 7 = 247 ∧ e4 3 5 2 7 = 210 := by decide
theorem sym_perm_10 : e1 3 5 7 2 = 17 ∧ e2 3 5 7 2 = 101 ∧ e3 3 5 7 2 = 247 ∧ e4 3 5 7 2 = 210 := by decide
theorem sym_perm_11 : e1 3 7 2 5 = 17 ∧ e2 3 7 2 5 = 101 ∧ e3 3 7 2 5 = 247 ∧ e4 3 7 2 5 = 210 := by decide
theorem sym_perm_12 : e1 3 7 5 2 = 17 ∧ e2 3 7 5 2 = 101 ∧ e3 3 7 5 2 = 247 ∧ e4 3 7 5 2 = 210 := by decide
theorem sym_perm_13 : e1 5 2 3 7 = 17 ∧ e2 5 2 3 7 = 101 ∧ e3 5 2 3 7 = 247 ∧ e4 5 2 3 7 = 210 := by decide
theorem sym_perm_14 : e1 5 2 7 3 = 17 ∧ e2 5 2 7 3 = 101 ∧ e3 5 2 7 3 = 247 ∧ e4 5 2 7 3 = 210 := by decide
theorem sym_perm_15 : e1 5 3 2 7 = 17 ∧ e2 5 3 2 7 = 101 ∧ e3 5 3 2 7 = 247 ∧ e4 5 3 2 7 = 210 := by decide
theorem sym_perm_16 : e1 5 3 7 2 = 17 ∧ e2 5 3 7 2 = 101 ∧ e3 5 3 7 2 = 247 ∧ e4 5 3 7 2 = 210 := by decide
theorem sym_perm_17 : e1 5 7 2 3 = 17 ∧ e2 5 7 2 3 = 101 ∧ e3 5 7 2 3 = 247 ∧ e4 5 7 2 3 = 210 := by decide
theorem sym_perm_18 : e1 5 7 3 2 = 17 ∧ e2 5 7 3 2 = 101 ∧ e3 5 7 3 2 = 247 ∧ e4 5 7 3 2 = 210 := by decide
theorem sym_perm_19 : e1 7 2 3 5 = 17 ∧ e2 7 2 3 5 = 101 ∧ e3 7 2 3 5 = 247 ∧ e4 7 2 3 5 = 210 := by decide
theorem sym_perm_20 : e1 7 2 5 3 = 17 ∧ e2 7 2 5 3 = 101 ∧ e3 7 2 5 3 = 247 ∧ e4 7 2 5 3 = 210 := by decide
theorem sym_perm_21 : e1 7 3 2 5 = 17 ∧ e2 7 3 2 5 = 101 ∧ e3 7 3 2 5 = 247 ∧ e4 7 3 2 5 = 210 := by decide
theorem sym_perm_22 : e1 7 3 5 2 = 17 ∧ e2 7 3 5 2 = 101 ∧ e3 7 3 5 2 = 247 ∧ e4 7 3 5 2 = 210 := by decide
theorem sym_perm_23 : e1 7 5 2 3 = 17 ∧ e2 7 5 2 3 = 101 ∧ e3 7 5 2 3 = 247 ∧ e4 7 5 2 3 = 210 := by decide
theorem sym_perm_24 : e1 7 5 3 2 = 17 ∧ e2 7 5 3 2 = 101 ∧ e3 7 5 3 2 = 247 ∧ e4 7 5 3 2 = 210 := by decide

/-! #### §2 硬活②：对称函数族与 42 互素（逐个证明） -/

/-- 对称层成员 17 与 42 互素。 -/
theorem coprime_42_17 : Nat.gcd 42 17 = 1 := by decide

/-- 对称层成员 101（e₂）与 42 互素。 -/
theorem coprime_42_101 : Nat.gcd 42 101 = 1 := by decide

/-- 对称层成员 247（e₃）与 42 互素。 -/
theorem coprime_42_247 : Nat.gcd 42 247 = 1 := by decide

/-- 对称层成员 289（e₁²）与 42 互素。 -/
theorem coprime_42_289 : Nat.gcd 42 289 = 1 := by decide

/-- 对称层成员 137（α⁻¹ 整数部分）与 42 互素。 -/
theorem coprime_42_137 : Nat.gcd 42 137 = 1 := by decide

/-! #### §3 硬活③：商家族的纯 {2,5} 平面性 -/

/-- 商 20 = 2²·5 整除 2²·5（平凡成员）。 -/
example : (20 : Nat) ∣ 2^2 * 5 := by decide

/-- 商 10 = 2·5 整除 2²·5。 -/
example : (10 : Nat) ∣ 2^2 * 5 := by decide

/-- 商 5 整除 2²·5。 -/
example : (5 : Nat) ∣ 2^2 * 5 := by decide

/-- 商 4 = 2² 整除 2²·5。 -/
example : (4 : Nat) ∣ 2^2 * 5 := by decide

/-- 商家族全体整除 20 = 2²·5（平面性的统一表述：
    整除传递 ⇒ 商的素因子只可能是 2 或 5）。 -/
theorem quotients_dvd_20 :
    (20 ∣ 20) ∧ (10 ∣ 20) ∧ (5 ∣ 20) ∧ (4 ∣ 20) := by decide

/-- 3 不整除任何商（平面性否定面）。 -/
theorem three_dvd_none :
    ¬(3 ∣ 20) ∧ ¬(3 ∣ 10) ∧ ¬(3 ∣ 5) ∧ ¬(3 ∣ 4) := by decide

/-- 7 不整除任何商（平面性否定面）。 -/
theorem seven_dvd_none :
    ¬(7 ∣ 20) ∧ ¬(7 ∣ 10) ∧ ¬(7 ∣ 5) ∧ ¬(7 ∣ 4) := by decide

/-! #### §4 硬活④：210 铰链唯一性 -/

/-- **铰链唯一性**：对称函数族 {17, 101, 247, 289, 137, 210} 中，
    被 42 整除的恰有 210 一个。

    上层建筑搭在基底上，接触面不是一片，是一个铰链点。 -/
theorem hinge_unique (x : Nat)
    (h : x = 17 ∨ x = 101 ∨ x = 247 ∨ x = 289 ∨ x = 137 ∨ x = 210) :
    (42 ∣ x ↔ x = 210) := by
  rcases h with h | h | h | h | h | h
  · subst h; exact ⟨fun hd => absurd hd (by decide), fun he => absurd he (by decide)⟩
  · subst h; exact ⟨fun hd => absurd hd (by decide), fun he => absurd he (by decide)⟩
  · subst h; exact ⟨fun hd => absurd hd (by decide), fun he => absurd he (by decide)⟩
  · subst h; exact ⟨fun hd => absurd hd (by decide), fun he => absurd he (by decide)⟩
  · subst h; exact ⟨fun hd => absurd hd (by decide), fun he => absurd he (by decide)⟩
  · subst h; exact ⟨fun _hd => rfl, fun _he => by decide⟩

/-! #### §5 硬活⑤：商的非不变性——与①对照的严格二分 -/

/-- 商公式（时间圆一系的提取）：q = p₁²·p₃。
    840/42 = 2²·5 = 20：商依赖基底元素的**具体身份**，
    不是基底的对称函数。 -/
def q_time (p1 p3 : Nat) : Nat := p1^2 * p3

/-- 商公式给出账本科目：q_time 2 5 = 20（重子预算）。 -/
example : q_time 2 5 = 20 := rfl

/-- **商的非不变性**：交换基底元素 2 与 5，同一商公式
    从 20 变为 50——商家族不是置换不变的。 -/
theorem quotient_not_invariant : q_time 2 5 ≠ q_time 5 2 := by
  decide

/-- 对照：同一置换（交换 2 与 5）下，对称函数全部不变。 -/
theorem sym_invariant_swap25 :
    e1 2 3 5 7 = e1 5 3 2 7 ∧ e2 2 3 5 7 = e2 5 3 2 7
    ∧ e3 2 3 5 7 = e3 5 3 2 7 ∧ e4 2 3 5 7 = e4 5 3 2 7 := by
  decide

/-- **全局 vs 分层的严格二分**：存在一个基底置换（交换 2 与 5），
    使得对称函数全部不变（全局），而商公式改变（分层）。
    这是「对称层是全局强约束、尺度层是各层级分别的」的可机检内核。 -/
theorem global_vs_layered :
    (e1 2 3 5 7 = e1 5 3 2 7 ∧ e2 2 3 5 7 = e2 5 3 2 7
      ∧ e3 2 3 5 7 = e3 5 3 2 7 ∧ e4 2 3 5 7 = e4 5 3 2 7)
    ∧ (q_time 2 5 ≠ q_time 5 2) :=
  ⟨sym_invariant_swap25, quotient_not_invariant⟩

/-! #### §6 21/42 家族：105 入列后最大公约数掉到 21 -/

/-- **21 家族主定理**：把奇数成员 105（θ=π/2 定理中的数）加入
    四大尺度常数，最大公约数恰好从 42 掉到 21。 -/
theorem gcd_family5_eq_21 :
    Nat.gcd 840 (Nat.gcd 420 (Nat.gcd 210 (Nat.gcd 168 105))) = 21 := by
  decide

/-- 42 除不尽 105——这正是 21 相对 42 的独有领地。 -/
theorem not_dvd_42_105 : ¬(42 ∣ 105) := by decide

/-- **21 家族判据**：对任意 x，
    gcd(840,420,210,168,105,x) = 21 ⟺ 21 ∣ x。
    即：把 105 算上之后，家族恰为 21 的倍数。 -/
theorem family_closure_21 (x : Nat) :
    Nat.gcd (Nat.gcd 840 (Nat.gcd 420 (Nat.gcd 210 (Nat.gcd 168 105)))) x = 21
      ↔ 21 ∣ x := by
  have hG : Nat.gcd 840 (Nat.gcd 420 (Nat.gcd 210 (Nat.gcd 168 105))) = 21 :=
    gcd_family5_eq_21
  rw [hG]
  constructor
  · intro h
    have hd := Nat.gcd_dvd_right 21 x
    rw [h] at hd
    exact hd
  · intro h
    exact Nat.gcd_eq_left h

/-- 21 的出身：21 = 3×7——基底两对劈分 {2,5}∣{3,7} 中 {3,7} 一对的乘积。 -/
example : (21 : Nat) = 3 * 7 := rfl

/-- 基底全乘积的两对劈分：210 = 21 × 10，两个乘积都是账本科目
    （10 = 正反对数）。 -/
example : (210 : Nat) = 21 * 10 := rfl

/-- 21 家族的商：840/21 = 40。 -/
example : 840 / 21 = 40 := rfl

/-- 21 家族的商：420/21 = 20（重子预算）。 -/
example : 420 / 21 = 20 := rfl

/-- 21 家族的商：210/21 = 10（正反对数）。 -/
example : 210 / 21 = 10 := rfl

/-- 21 家族的商：168/21 = 8。 -/
example : 168 / 21 = 8 := rfl

/-- 21 家族的商：105/21 = 5（被排除元素）。 -/
example : 105 / 21 = 5 := rfl

/-- 21 家族商 {40,20,10,8,5} 的最大公约数 = 1
    （40 与 5 互素之外的横跨：8 与 5 互素压到 1）。 -/
example : Nat.gcd 40 (Nat.gcd 20 (Nat.gcd 10 (Nat.gcd 8 5))) = 1 := by decide

/-! #### §7 「5 当循环」模 5 相容性检查（只评估，不升格） -/

/-- 相容性事实一：5 整除三个尺度常数 210、420、840。 -/
theorem five_dvd_scales : (5 ∣ 210) ∧ (5 ∣ 420) ∧ (5 ∣ 840) := by decide

/-- 相容性事实二：商链 42 → 84 → 168 是 ×2 递推。 -/
example : (84 : Nat) = 2 * 42 ∧ 168 = 2 * 84 := by decide

/-- 相容性事实三：商链在模 5 下恰走 2 的幂——
    42 ≡ 2, 84 ≡ 4, 168 ≡ 3 (mod 5)，即 2¹, 2², 2³ (mod 5)。 -/
theorem quotient_chain_mod5 :
    42 % 5 = 2 ∧ 84 % 5 = 4 ∧ 168 % 5 = 3 := by decide

/-- 2 的幂在模 5 下是 4 步循环：2, 4, 3, 1, 2, …
    商链的模 5 轨迹落在这个循环的前三步上。 -/
theorem pow2_mod5_cycle :
    2^1 % 5 = 2 ∧ 2^2 % 5 = 4 ∧ 2^3 % 5 = 3 ∧ 2^4 % 5 = 1 := by
  decide

/-! #### §8 分层可变性原理的最小机检面 -/

/-- 分层可变性原理的可机检内核 = global_vs_layered 二分：
    底层（对称函数）置换不变，高层（商公式）随置换改变。
    「底层法则随时间不变」的时间维度未形式化——Nat 算术无时间参数，
    如实标缺口；本定理只覆盖「层级」维度，不覆盖「时间」维度。 -/
def layering_machine_checkable_core := global_vs_layered

/-! #### 公理审计 -/

#print axioms e1_swap12
#print axioms e2_swap12
#print axioms e3_swap12
#print axioms e4_swap12
#print axioms sym_perm_1
#print axioms sym_perm_24
#print axioms coprime_42_17
#print axioms coprime_42_101
#print axioms coprime_42_247
#print axioms coprime_42_289
#print axioms coprime_42_137
#print axioms quotients_dvd_20
#print axioms three_dvd_none
#print axioms seven_dvd_none
#print axioms hinge_unique
#print axioms quotient_not_invariant
#print axioms sym_invariant_swap25
#print axioms global_vs_layered
#print axioms gcd_family5_eq_21
#print axioms not_dvd_42_105
#print axioms family_closure_21
#print axioms five_dvd_scales
#print axioms quotient_chain_mod5
#print axioms pow2_mod5_cycle

end CSQIT.LayerStrictify
