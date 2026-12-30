import Init
import Init.Omega

/-! ============================================================================
   统一表达探索：42 作为尺度层的公因式（2026-12-30，W1 实验层）
   ============================================================================

   来源：用户主张「从 2、3、5、7 到宇宙万事万物，一定有个共同的表达」。
   本模块把主会话当场验证的「公因式」结论落成 Lean 命题
   （零外部依赖、零新增公理、零 sorry；仅用 Lean 核心库 Init）。

   主结论：
   ① 一般引理 gcd_mul_left：gcd(k·a, k·b) = k·gcd(a,b)（k > 0）——
      公因式可以整体提出；四数形式 gcd_mul_left4 同理。
   ② 主定理：四大尺度常数 840（时间圆）、420（闭包）、210（基底积）、
      168（PSL(2,7) 群阶）的最大公约数 = 42。
   ③ 商家族 {20, 10, 5, 4}：840=42×20、420=42×10、210=42×5、168=42×4；
      商家族的最大公约数 = 1——42 恰是被四个常数共同锁定的公共部分，
      因为商家族横跨互素元素（4 与 5 互素），公共因子被压到 42 为止。
   ④ 42 的出身：42 = 210/5 = e₄/p₃（基底全乘积除以被排除元素），
      也是 gcd(210, 168) = gcd(e₄, PSL)——基底乘积与群阶的公共部分。
      被排除的 p₃ = 5 恰是唯一不出现在 PSL(2,7)=2³·3·7 里的基底元素。
   ⑤ 家族封闭性刻画：对任意 x，gcd(840,420,210,168,x) = 42 ⟺ 42 ∣ x。
      即「42 家族 = 42 的倍数」，一个可操作的入族判据。
      账本常数成员：840、420、210、168、84、1260、294、714（第二组谓词积）。
      破坏者：17（e₁，与 42 互素）、289（e₁²）、137（α⁻¹ 整数部分）、
      101（e₂）、247（e₃）、2357（连写）、111（暗物质分子，gcd=3）、
      12（A₄ 群阶，gcd=6）、60（A₅ 群阶，gcd=6）、20、10、5、4（商家族自身）。
   ⑥ 统一表达形态：每个尺度常数 = (e₄/p₃) × qᵢ，
      qᵢ ∈ {p₁²·p₃, p₁·p₃, p₃, p₁²}——商家族只含 p₁=2 与 p₃=5 的幂。
   ⑦ 诚实边界：对称函数层（17、101、247、289）与 42 全部互素——
      「42 公因式」覆盖尺度层（840/420/210/168 一族），
      不覆盖对称函数层（e₁/e₂/e₃ 一族）。两层在 gcd 意义下不相通。
      三个群阶中只有 PSL=168 承载完整 42；A₄=12、A₅=60 只到 6。

   层级：全部为 W1（Nat 上的纯算术）。
   物理读法（42 当接缝、商为账本科目、「共同表达即万物公式」）
   不在本模块，属 W3 诠释，不升格。
   不证明什么：基底选择的正当性（声明选择，见账本 2026-12-30 口径）；
   「42 是唯一可能的公因式」（本模块只证它「是」，不证它「唯一被选中」）。
   -/

namespace CSQIT.CommonExpression

/-! #### §0 一般引理：公因式可整体提出 -/

/-- 模的右分配：(k·b) % (k·a) = k·(b % a)（k > 0）。 -/
theorem mod_mul_right (k b a : Nat) (hk : 0 < k) :
    (k * b) % (k * a) = k * (b % a) := by
  cases a with
  | zero => rw [Nat.mul_zero, Nat.mod_zero, Nat.mod_zero]
  | succ a =>
    have hlt : k * (b % (a + 1)) < k * (a + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b (Nat.zero_lt_succ a)) hk
    have hkey : k * b = (k * (a + 1)) * (b / (a + 1)) + k * (b % (a + 1)) := by
      have h := Nat.div_add_mod b (a + 1)
      calc k * b = k * ((a + 1) * (b / (a + 1)) + b % (a + 1)) := by rw [h]
        _ = k * ((a + 1) * (b / (a + 1))) + k * (b % (a + 1)) := Nat.mul_add k _ _
        _ = (k * (a + 1)) * (b / (a + 1)) + k * (b % (a + 1)) := by rw [Nat.mul_assoc]
    rw [hkey, Nat.mul_comm (k * (a + 1)) (b / (a + 1)), Nat.add_comm,
        Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hlt

/-- **公因式提出**：gcd(k·a, k·b) = k·gcd(a,b)（k > 0）。

    这是「共同表达」的一般形态：若一组量都含公因子 k，
    则它们的最大公约数 = k ×（去掉 k 后的最大公约数）。 -/
theorem gcd_mul_left (k : Nat) (hk : 0 < k) (a : Nat) :
    ∀ (b : Nat), Nat.gcd (k * a) (k * b) = k * Nat.gcd a b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero =>
      rw [Nat.mul_zero, Nat.gcd_zero_left, Nat.gcd_zero_left]
    | succ a =>
      have hpos : 0 < a + 1 := Nat.zero_lt_succ a
      have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b hpos
      have hstep := ih (b % (a + 1)) hlt (a + 1)
      have hrhs : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) :=
        Nat.gcd_rec (a + 1) b
      have hrec : Nat.gcd (k * (a + 1)) (k * b)
          = Nat.gcd ((k * b) % (k * (a + 1))) (k * (a + 1)) :=
        Nat.gcd_rec (k * (a + 1)) (k * b)
      rw [hrec, mod_mul_right k b (a + 1) hk, hstep, hrhs]

/-- 公因式提出的四数形式：
    gcd(k·a, k·b, k·c, k·d) = k·gcd(a, b, c, d)（k > 0）。 -/
theorem gcd_mul_left4 (k a b c d : Nat) (hk : 0 < k) :
    Nat.gcd (k * a) (Nat.gcd (k * b) (Nat.gcd (k * c) (k * d)))
      = k * Nat.gcd a (Nat.gcd b (Nat.gcd c d)) := by
  rw [gcd_mul_left k hk c d, gcd_mul_left k hk b (Nat.gcd c d),
      gcd_mul_left k hk a (Nat.gcd b (Nat.gcd c d))]

/-! #### §1 四大尺度常数的分解（商家族） -/

/-- 时间圆 840 = 42 × 20（商 20 = 重子预算 = p₁²·p₃）。 -/
example : 840 = 42 * 20 := rfl

/-- 闭包 420 = 42 × 10（商 10 = 正反对数 = p₁·p₃）。 -/
example : 420 = 42 * 10 := rfl

/-- 基底积 210 = 42 × 5（商 5 = 被排除元素 p₃）。 -/
example : 210 = 42 * 5 := rfl

/-- 群阶 168 = 42 × 4（商 4 = p₁²）。 -/
example : 168 = 42 * 4 := rfl

/-! #### §2 主定理：四大尺度常数的最大公约数 = 42 -/

/-- **主定理**：gcd(840, 420, 210, 168) = 42。

    四个独立出身的尺度常数——时间圆、闭包、基底全乘积、群阶——
    被压到最后剩下的公共部分恰好是 42。 -/
theorem gcd_scales_eq_42 :
    Nat.gcd 840 (Nat.gcd 420 (Nat.gcd 210 168)) = 42 := by
  decide

/-- 商家族 {20, 10, 5, 4} 的最大公约数 = 1。

    42 之所以是「压到底的公共部分」：商家族横跨互素元素
    （4 = 2² 与 5 互素），公共因子被压到 1，于是原四数的
    公共部分恰好只剩提出来的 42。 -/
theorem gcd_quotients_eq_1 :
    Nat.gcd 20 (Nat.gcd 10 (Nat.gcd 5 4)) = 1 := by
  decide

/-- 主定理的一般形式：四尺度常数 = 42 × 商家族，故
    gcd = 42 × gcd(商家族) = 42 × 1 = 42。
    与 gcd_scales_eq_42 互相印证（两条独立路线得到同一个 42）。 -/
theorem gcd_scales_via_quotients :
    Nat.gcd (42 * 20) (Nat.gcd (42 * 10) (Nat.gcd (42 * 5) (42 * 4)))
      = 42 * Nat.gcd 20 (Nat.gcd 10 (Nat.gcd 5 4)) := by
  exact gcd_mul_left4 42 20 10 5 4 (by omega)

/-! #### §3 42 的出身：e₄/p₃ = gcd(e₄, PSL) = 42 -/

/-- 42 = 210/5：基底全乘积除以被排除元素 p₃ = 5。 -/
example : 210 / 5 = 42 := rfl

/-- 42 = gcd(210, 168)：基底乘积 e₄ 与 PSL(2,7) 群阶的公共部分。

    5 是唯一不出现在 168 = 2³·3·7 里的基底元素——
    「被排除的元素」与「群阶里缺席的素因子」是同一个事实。 -/
theorem gcd_e4_psl_eq_42 : Nat.gcd 210 168 = 42 := by
  decide

/-! #### §4 42 家族的封闭性刻画 -/

/-- **家族判据**：对任意 x，gcd(840,420,210,168,x) = 42 ⟺ 42 ∣ x。

    即：42 家族恰为 42 的倍数。一个常数加入后不破坏 42 的公因式地位，
    当且仅当它是 42 的倍数——可操作的入族条件。 -/
theorem family_closure (x : Nat) :
    Nat.gcd (Nat.gcd 840 (Nat.gcd 420 (Nat.gcd 210 168))) x = 42 ↔ 42 ∣ x := by
  have hG : Nat.gcd 840 (Nat.gcd 420 (Nat.gcd 210 168)) = 42 :=
    gcd_scales_eq_42
  rw [hG]
  constructor
  · intro h
    have hd := Nat.gcd_dvd_right 42 x
    rw [h] at hd
    exact hd
  · intro h
    exact Nat.gcd_eq_left h

/-! #### §5 家族成员与非成员（账本常数逐个钉死） -/

/-- 成员：840、420、210、168（定义性成员）。 -/
example : 42 ∣ 840 := by decide
example : 42 ∣ 420 := by decide
example : 42 ∣ 210 := by decide
example : 42 ∣ 168 := by decide

/-- 成员：84、1260、294、714（第二组谓词 {2,3,7,17} 的全乘积）。 -/
example : 42 ∣ 84 := by decide
example : 42 ∣ 1260 := by decide
example : 42 ∣ 294 := by decide
example : 42 ∣ 714 := by decide

/-- 非成员：商家族自身（20、10、5、4）——它们是 42 的「余部」。 -/
example : ¬ (42 ∣ 20) := by decide
example : ¬ (42 ∣ 10) := by decide
example : ¬ (42 ∣ 5) := by decide
example : ¬ (42 ∣ 4) := by decide

/-- 非成员：对称函数层与 42 全部互素。 -/
example : Nat.gcd 42 17 = 1 := by decide
example : Nat.gcd 42 289 = 1 := by decide
example : Nat.gcd 42 101 = 1 := by decide
example : Nat.gcd 42 247 = 1 := by decide
example : Nat.gcd 42 137 = 1 := by decide
example : Nat.gcd 42 2357 = 1 := by decide

/-- 非成员（部分保留）：111 与 42 的 gcd = 3，12 与 60 只到 6。 -/
example : Nat.gcd 42 111 = 3 := by decide
example : Nat.gcd 42 12 = 6 := by decide
example : Nat.gcd 42 60 = 6 := by decide

/-- 三个群阶中只有 PSL = 168 承载完整 42。 -/
example : Nat.gcd 42 168 = 42 := by decide

/-! #### §6 统一表达形态：尺度常数 = (e₄/p₃) × q，q 只含 {2,5} 的幂 -/

/-- 840 = (210/5) × (2²·5)：商 = p₁²·p₃。 -/
example : 840 = (210 / 5) * (2^2 * 5) := by decide

/-- 420 = (210/5) × (2·5)：商 = p₁·p₃。 -/
example : 420 = (210 / 5) * (2 * 5) := by decide

/-- 210 = (210/5) × 5：商 = p₃。 -/
example : 210 = (210 / 5) * 5 := by decide

/-- 168 = (210/5) × 2²：商 = p₁²。 -/
example : 168 = (210 / 5) * 2^2 := by decide

/-! #### 公理审计 -/

#print axioms mod_mul_right
#print axioms gcd_mul_left
#print axioms gcd_mul_left4
#print axioms gcd_scales_eq_42
#print axioms gcd_quotients_eq_1
#print axioms gcd_scales_via_quotients
#print axioms gcd_e4_psl_eq_42
#print axioms family_closure

end CSQIT.CommonExpression
