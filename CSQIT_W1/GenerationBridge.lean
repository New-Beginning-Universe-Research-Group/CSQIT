/- ============================================================================
GenerationBridge — 墓碑模块（v23.0.0 严格化，第八轮）
文件: CSQIT_W1/GenerationBridge.lean
日期: 2026-11-05

## 本模块已降级为墓碑

原模块（1,947 行，v17.0.0）从未编译通过：注释块失衡、30+ 硬错误，
且承载全库唯一真 sorry（旧 :1427）。第八轮判定其核心命题为**假**，
故不再作为定理模块维护。原文保留于 `GenerationBridge_legacy.lean.disabled`
（扩展名非 `.lean`，不参与构建；git 历史亦完整保留）。

## 判定依据（详见 BOUNDARIES §8）

核心命题 `curvature_energy_strict_decreasing`
（StrictAnti (fun n => curvature_energy n _)）**为假**：

  · curvature_energy(n) = C · (8/n)^(¼·log₂(n/8)) 是**以 n = 8 为峰值
    的对数正态型函数**：n < 8 递增、n > 8 递减；
  · 具体反例：1 < 8，但 f(1) = C·8^(-3/4) < C = f(8)，故 f 在 [1,8]
    上递增，违反全定义域严格反单调；
  · 反例已在 [CurvatureEnergyRefutation.lean](CSQIT_W1/CurvatureEnergyRefutation.lean)
    形式化证否：`curvature_energy_not_strict_decreasing`、
    `curvature_energy_counterexample`（零 sorry、零新增 axiom）。

因此"curvature_energy 严格递减"**不能**作为定理写入；论文中该条须改为
"n ≥ 8 上严格递减"（若要保留），或按 BOUNDARIES §8 的修订建议降级。

## 本模块保留的可编译内容（原文件 §1–§2 中实测可通过的部分）

以下为原模块中经实测可编译的纯数论事实（三个群阶的素因子分解与
Hurwitz 阶条件），保留作为基石记录；其余内容（能标演化、桥接、
校准断言等）全部随原文退役，其地位见 BOUNDARIES §8。
============================================================================ -/

import CSQIT_W1.MinimalCost

namespace CSQIT_W1.GenerationBridge

open CSQIT_W1.MinimalCost
open CSQIT_W1.MinimalCost.WeavingBase

/-! ### 保留：三个基底群的阶与素因子分解（纯数论，可编译） -/

/-- **定理**：A₄ 群阶在 mkBase 下素因子分解为 2²·3（W1 严格）。 -/
theorem A4_order_decompose : A4_order_B mkBase = 2^2 * 3 := by
  simp [A4_order_B, mkBase]
  <;> norm_num

/-- **定理**：A₅ 群阶在 mkBase 下素因子分解为 2²·3·5（W1 严格）。 -/
theorem A5_order_decompose : A5_order_B mkBase = 2^2 * 3 * 5 := by
  simp [A5_order_B, mkBase]
  <;> norm_num

/-- **定理**：PSL(2,7) 群阶在 mkBase 下素因子分解为 2³·3·7（W1 严格）。 -/
theorem PSL27_order_decompose : PSL27_order_B mkBase = 2^3 * 3 * 7 := by
  simp [PSL27_order_B, mkBase]
  <;> norm_num

/-- Hurwitz 三角群的三个阶条件 (2,3,7)。 -/
def hurwitzOrders : List ℕ := [2, 3, 7]

/-- (2,3,7) 恰为基底 P 去掉 p₃ = 5 后的子集。 -/
-- 层级：W1 严格（列表等式由 mkBase 的字面定义经 rfl 直接成立，无额外前提）。
theorem hurwitz_orders_eq_base_subset :
    hurwitzOrders = [mkBase.p1, mkBase.p2, mkBase.p4] := by
  rfl

end CSQIT_W1.GenerationBridge
