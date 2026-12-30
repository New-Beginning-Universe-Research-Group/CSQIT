import Init
import Init.Omega

/-! ============================================================================
   公约数/整除表述：SatisfiesQ 的整除重述（2026-12-30，W1 实验层）
   ============================================================================

   来源：用户问题「可不可以表示为：公约数」。
   本模块把主会话当场枚举验证的三层结论落成 Lean 命题（零外部依赖、
   零新增公理、零 sorry；仅用 Lean 核心库 Init）。

   定义与 IndependenceCheck.lean L662 的 SatisfiesQ 逐字一致（独立重述，避免依赖）：
     SatisfiesQ a b c d : e₁² − e₃ = a·b·d（排除第三个元素 c 的乘积）。

   主结论：
   ① sat_imp_div：谓词 ⇒ 全乘积 P = (e₁²−e₃)·c（整除且商恰为第三元素）。
      纯乘法交换，无前提。{2,3,5,7} 给 P=210=(17²−247)·5=42·5。
   ② div_imp_sat：反向（c>0 时）——整除重述（带商条件）⇒ 谓词。
      合起来：sat_iff_div_quotient，谓词与「P = (e₁²−e₃)·c」等价。
   ③ 公约数读法：v ∣ P 时 gcd(v, P) = v（Nat.gcd_eq_left）——
      「v 是 v 与 P 的最大公约数」即用户所说「表示为公约数」的精确形式。
   ④ 诚实边界（严格更弱性）：去掉商条件后整除严格弱于谓词——
      反例 (1,2,9,9)：e₁²−e₃ = 162，P = 162，整除成立，
      但谓词要求 162 = 1·2·9 = 18，不成立。
      [1,40]⁴ 枚举（Python 侧核验）：整除-only 共 1908 例，谓词 96 例；
      [1,12]⁴：整除-only 468 例，谓词 36 例。谓词 ⇒ 整除零反例。
   ⑤ 数值实例：gcd(210, 714) = 42（两素数基底全乘积的最大公约数
      = 共享元素 {2,3,7} 之积）；gcd(168, 210) = 42（PSL(2,7) 群阶与
      基底乘积的最大公约数恰为谓词值）。
   ⑥ 谓词值 42 的非唯一性：v = 42 在 [1,12]⁴ 有 12 个解——
      {2,3,5,7} 的 6 个排列与 {2,3,12,7} 的 6 个排列。42 作为「值」
      不唯一于基底（诚实标注，勿过度解读）。

   层级：全部为 W1（Nat 上的纯算术）。
   物理读法（42 当接缝、商 20/10/5 为账本科目）不在本模块，属 W3 诠释。
   不证明什么：基底选择的正当性（那是声明选择，见账本 2026-12-30 口径修正）。
   -/

namespace CSQIT.GCDRestate

/-- 初等对称量：e₁（元素之和）。 -/
@[reducible] def E1 (a b c d : Nat) : Nat := a + b + c + d

/-- 初等对称量：e₃（三元乘积之和）。 -/
@[reducible] def E3 (a b c d : Nat) : Nat := a * b * c + a * b * d + a * c * d + b * c * d

/-- 全乘积 P = a·b·c·d。 -/
@[reducible] def Prod4 (a b c d : Nat) : Nat := a * b * c * d

/-- 分类谓词：e₁² − e₃ = a·b·d（Nat 截断减法；与 IndependenceCheck.lean L662 逐字一致）。 -/
@[reducible] def SatisfiesQ' (a b c d : Nat) : Prop :=
  E1 a b c d ^ 2 - E3 a b c d = a * b * d

/-! #### ① 谓词 ⇒ 整除且商为第三元素（纯乘法交换，无前提） -/

theorem sat_imp_div (a b c d : Nat) (hS : SatisfiesQ' a b c d) :
    Prod4 a b c d = (E1 a b c d ^ 2 - E3 a b c d) * c := by
  rw [hS]
  exact Nat.mul_right_comm (a * b) c d

/-! #### ② 整除且商为第三元素 ⇒ 谓词（需 c > 0） -/

theorem div_imp_sat (a b c d : Nat) (hc : 0 < c)
    (hP : Prod4 a b c d = (E1 a b c d ^ 2 - E3 a b c d) * c) :
    SatisfiesQ' a b c d := by
  have key : (E1 a b c d ^ 2 - E3 a b c d) * c = a * b * d * c := by
    rw [← hP]
    exact Nat.mul_right_comm (a * b) c d
  exact Nat.mul_right_cancel (m := c) hc key

/-! #### 等价：谓词 ⟺ P = (e₁²−e₃)·c -/

theorem sat_iff_div_quotient (a b c d : Nat) (hc : 0 < c) :
    SatisfiesQ' a b c d ↔ Prod4 a b c d = (E1 a b c d ^ 2 - E3 a b c d) * c :=
  ⟨sat_imp_div a b c d, div_imp_sat a b c d hc⟩

/-! #### ③ 公约数读法：v ∣ P 时 v 就是 gcd(v, P) -/

theorem gcd_eq_self_of_dvd {v P : Nat} (h : v ∣ P) : Nat.gcd v P = v :=
  Nat.gcd_eq_left h

/-! #### ④ 诚实边界：去掉商条件，整除严格弱于谓词（反例 1,2,9,9） -/

/-- 反例：e₁²−e₃ = 441 − 279 = 162，P = 162，整除成立。 -/
example : (E1 1 2 9 9 ^ 2 - E3 1 2 9 9) ∣ Prod4 1 2 9 9 := ⟨1, rfl⟩

/-- 同一反例上谓词不成立：162 ≠ 1·2·9 = 18。 -/
example : ¬ SatisfiesQ' 1 2 9 9 := by
  show ¬((1 + 2 + 9 + 9) ^ 2 - (1 * 2 * 9 + 1 * 2 * 9 + 1 * 9 * 9 + 2 * 9 * 9) = 1 * 2 * 9)
  omega

/-! #### ⑤ 数值实例（定义展开后为封闭数值，rfl/decide 钉死） -/

/-- {2,3,5,7} 满足谓词：17² − 247 = 42 = 2·3·7。 -/
example : SatisfiesQ' 2 3 5 7 := rfl

/-- {2,3,7,17} 满足谓词：29² − 739 = 102 = 2·3·17。 -/
example : SatisfiesQ' 2 3 7 17 := rfl

/-- 整除重述实例：210 = 42 · 5（商 5 = 第三元素）。 -/
example : Prod4 2 3 5 7 = (E1 2 3 5 7 ^ 2 - E3 2 3 5 7) * 5 := rfl

/-- 整除重述实例：714 = 102 · 7（商 7 = 第三元素）。 -/
example : Prod4 2 3 7 17 = (E1 2 3 7 17 ^ 2 - E3 2 3 7 17) * 7 := rfl

/-- 两素数基底全乘积的最大公约数 = 42 = 2·3·7（共享元素之积）。 -/
example : Nat.gcd 210 714 = 42 := by decide

/-- PSL(2,7) 群阶 168 与基底乘积 210 的最大公约数亦为 42。 -/
example : Nat.gcd 168 210 = 42 := by decide

/-- 谓词值 42 非基底唯一：{2,3,12,7} 的谓词值同为 42。 -/
example : SatisfiesQ' 2 3 12 7 := rfl

/-! #### 公理审计 -/

#print axioms sat_imp_div
#print axioms div_imp_sat
#print axioms sat_iff_div_quotient
#print axioms gcd_eq_self_of_dvd

end CSQIT.GCDRestate
