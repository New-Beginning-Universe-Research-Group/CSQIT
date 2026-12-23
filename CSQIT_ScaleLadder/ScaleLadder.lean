/- ================================================================================
CSQIT — 乘法尺度阶梯：线性表与乘法群矛盾的修复
文件: CSQIT_ScaleLadder/ScaleLadder.lean
日期: 2026-12-23

================================================================================
定位与动机
================================================================================

背景：CSQIT_TimeScale/Scale.lean 已把「尺度 = 乘法群 ℝ₊」形式化为 A 档；
MulIndex.lean 建了 star-幺半群桥。但仓库的尺度表（时间坐标 t_n 按后继 +1
线性索引）与乘法群结构之间存在一个从未登记的代数矛盾：一张表不可能同时
是算术（等差）阶梯和几何（等比）阶梯，除非它是常数。

本文件三件事（全部 A 档，Mathlib 环境即可）：

  1. `arith_geo_only_const`：把上述矛盾落成定理——非零首项的数列若同时
     等差（步长 d）与等比（公比 r），则 d = 0 且 r = 1。线性尺度表必须
     二选一：要么放弃等差（搬到乘法群），要么放弃乘法（退化为常数表）。
  2. `log_ladder_additive`：修复路径——几何阶梯取对数后是算术阶梯。
     「尺度取对数才是维度」的阶梯版。
  3. 算术闭包阶梯 8 / 64 / 420 / 840 的乘法群定位：
     · `closure_ladder_seven_smooth`：四个值全部是 {2,3,5,7}-光滑数
       （素因子全 ≤ 7）——它们住在 WeavingBase = {2,3,5,7} 生成的
       乘法幺半群里，与基底四素数精确咬合。
     · `closure_ladder_not_geometric`：但四值不构成单一等比数列
       （比值 8、6.5625、2 互不相等）——闭包阶梯是乘法幺半群里的
       一串光滑数，不是一条等比阶梯。诚实登记：它接不上物理尺度的
       单一乘法阶梯，只接得上「光滑数集合」这个更弱的结构。

纪律：零新增 axiom、零 sorry；独立目录；不改任何既有文件。
================================================================================
-/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Nat.Factors

namespace CSQIT.ScaleLadder

/-! ## 1. 矛盾的落码：等差且等比 ⇒ 常数 -/

/-- **乘法尺度阶梯的代数矛盾（A 档）**：非零首项的数列若同时是
    等差数列（步长 `d`）和等比数列（公比 `r`），则 `d = 0` 且 `r = 1`。

    这是「线性尺度表 vs 乘法群」矛盾的精确形式：一张按后继索引的
    尺度表，不能既按加法步进又按乘法步进，除非它根本不动。
    修复方式只有一条：尺度表搬到乘法群上（几何阶梯），加法结构
    只属于对数坐标（见 `log_ladder_additive`）。 -/
theorem arith_geo_only_const (s : ℕ → ℝ) (hs0 : s 0 ≠ 0) (d r : ℝ)
    (ha : ∀ n, s (n + 1) = s n + d) (hg : ∀ n, s (n + 1) = s n * r) :
    d = 0 ∧ r = 1 := by
  have h1 : s 0 + d = s 0 * r := by rw [← ha 0, ← hg 0]
  have h2 : s 0 + 2 * d = s 0 * r * r := by
    have t1 : s 2 = s 1 * r := hg 1
    have t2 : s 1 = s 0 * r := hg 0
    have t3 : s 2 = s 1 + d := ha 1
    have t4 : s 1 = s 0 + d := ha 0
    rw [t2] at t1
    rw [t4] at t3
    linarith [t1, t3]
  have hd : d = s 0 * (r - 1) := by
    have hd1 : d = s 0 * r - s 0 := by linarith [h1]
    rw [hd1]
    ring
  have h3 : s 0 * (r - 1) ^ 2 = 0 := by
    have step1 : s 0 * (r - 1) ^ 2 = s 0 * r * r - (s 0 + 2 * (s 0 * (r - 1))) := by ring
    rw [step1, ← hd, h2]
    ring
  have h5 : (r - 1) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hs0
    · exact h
  have hr : r = 1 := by
    have h6 : r - 1 = 0 := sq_eq_zero_iff.mp h5
    linarith
  refine ⟨?_, hr⟩
  subst hr
  simp at hd
  exact hd

/-! ## 2. 修复路径：几何阶梯取对数后是算术阶梯 -/

/-- **对数阶梯（A 档）**：几何阶梯 `n ↦ r^n`（`r > 1`）取对数后是
    算术阶梯——每步加 `log r`。这就是「尺度取对数才是维度」的
    阶梯版：乘法群上的等比，在对数坐标下是加法线序上的等差。 -/
theorem log_ladder_additive (r : ℝ) (hr : 1 < r) (n : ℕ) :
    Real.log (r ^ (n + 1)) = Real.log (r ^ n) + Real.log r := by
  rw [pow_succ, Real.log_mul (pow_ne_zero n (by linarith : r ≠ 0)) (by linarith : r ≠ 0)]

/-- 几何阶梯严格递增（`r > 1`，A 档）：乘法阶梯沿索引单调，
    与对数坐标下的算术单调等价。 -/
theorem pow_ladder_strictMono (r : ℝ) (hr : 1 < r) :
    ∀ m n : ℕ, m < n → r ^ m < r ^ n := fun m n hmn =>
  pow_lt_pow_right₀ hr hmn

/-! ## 3. 算术闭包阶梯的乘法群定位 -/

/-- **闭包阶梯是 {2,3,5,7}-光滑数（A 档）**：8 = 2³、64 = 2⁶、
    420 = 2²·3·5·7、840 = 2³·3·5·7——四个闭包值的素因子全部落在
    基底四素数 {2,3,5,7} 里。它们住在 WeavingBase 生成的乘法幺半群
    中：闭包阶梯是乘法结构里的对象，不是加法结构里的对象。 -/
theorem closure_ladder_seven_smooth :
    (∀ p ∈ Nat.primeFactorsList 8, p ≤ 7) ∧
    (∀ p ∈ Nat.primeFactorsList 64, p ≤ 7) ∧
    (∀ p ∈ Nat.primeFactorsList 420, p ≤ 7) ∧
    (∀ p ∈ Nat.primeFactorsList 840, p ≤ 7) := by
  have le2 : ∀ p : ℕ, p ∣ 2 → p ≤ 7 := fun p h =>
    (Nat.le_of_dvd (show (0:ℕ) < 2 by decide) h).trans (by decide)
  have le3 : ∀ p : ℕ, p ∣ 3 → p ≤ 7 := fun p h =>
    (Nat.le_of_dvd (show (0:ℕ) < 3 by decide) h).trans (by decide)
  have le5 : ∀ p : ℕ, p ∣ 5 → p ≤ 7 := fun p h =>
    (Nat.le_of_dvd (show (0:ℕ) < 5 by decide) h).trans (by decide)
  have le7 : ∀ p : ℕ, p ∣ 7 → p ≤ 7 := fun p h =>
    (Nat.le_of_dvd (show (0:ℕ) < 7 by decide) h).trans (by decide)
  have key : ∀ p : ℕ, p.Prime → p ∣ 2 * 2 * 3 * 5 * 7 → p ≤ 7 := by
    intro p hp hdvd
    rcases (hp.dvd_mul).1 hdvd with h | h
    · rcases (hp.dvd_mul).1 h with h | h
      · rcases (hp.dvd_mul).1 h with h | h
        · rcases (hp.dvd_mul).1 h with h | h
          · exact le2 p (hp.dvd_of_dvd_pow (show p ∣ (2:ℕ)^1 from h))
          · exact le2 p h
        · exact le3 p h
      · exact le5 p h
    · exact le7 p h
  have key840 : ∀ p : ℕ, p.Prime → p ∣ 2 * 2 * 2 * 3 * 5 * 7 → p ≤ 7 := by
    intro p hp hdvd
    rcases (hp.dvd_mul).1 hdvd with h | h
    · rcases (hp.dvd_mul).1 h with h | h
      · rcases (hp.dvd_mul).1 h with h | h
        · rcases (hp.dvd_mul).1 h with h | h
          · rcases (hp.dvd_mul).1 h with h | h
            · exact le2 p (hp.dvd_of_dvd_pow (show p ∣ (2:ℕ)^1 from h))
            · exact le2 p h
          · exact le2 p h
        · exact le3 p h
      · exact le5 p h
    · exact le7 p h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := (Nat.mem_primeFactorsList (show ((8:ℕ) ≠ 0) by decide)).1 hp
    rw [show (8:ℕ) = 2 ^ 3 from by decide] at h
    exact le2 p (h.1.dvd_of_dvd_pow h.2)
  · intro p hp
    have h := (Nat.mem_primeFactorsList (show ((64:ℕ) ≠ 0) by decide)).1 hp
    rw [show (64:ℕ) = 2 ^ 6 from by decide] at h
    exact le2 p (h.1.dvd_of_dvd_pow h.2)
  · intro p hp
    have h := (Nat.mem_primeFactorsList (show ((420:ℕ) ≠ 0) by decide)).1 hp
    rw [show (420:ℕ) = 2 * 2 * 3 * 5 * 7 from by decide] at h
    exact key p h.1 h.2
  · intro p hp
    have h := (Nat.mem_primeFactorsList (show ((840:ℕ) ≠ 0) by decide)).1 hp
    rw [show (840:ℕ) = 2 * 2 * 2 * 3 * 5 * 7 from by decide] at h
    exact key840 p h.1 h.2

/-- **闭包阶梯不是等比数列（A 档）**：不存在公比 `r` 使
    64 = 8r、420 = 64r、840 = 420r 同时成立（前两个比值给出
    r = 8，代入得 420 = 512，矛盾）。

    诚实登记：闭包阶梯 8 < 64 < 420 < 840 是乘法幺半群里的一串
    {2,3,5,7}-光滑数，但不是单一等比阶梯——它接不上物理尺度的
    单一乘法阶梯，只接得上「光滑数集合」这个更弱的结构。 -/
theorem closure_ladder_not_geometric :
    ¬ ∃ r : ℚ, 64 = 8 * r ∧ 420 = 64 * r ∧ 840 = 420 * r := by
  rintro ⟨r, h1, h2, -⟩
  have hr8 : r = 8 := by
    field_simp at h1
    linarith
  rw [hr8] at h2
  norm_num at h2

end CSQIT.ScaleLadder
