import Lake
open Lake DSL

/-!
独立实验包：统一表达探索——42 作为尺度层公因式（W1）。
无外部依赖（不用 Mathlib），工具链与主仓库一致（lean4:v4.29.0-rc6）。
不注册进主仓库 lakefile，不影响主构建。
-/

package CSQIT_CommonExpression where
  version := v!"1.0.0"

@[default_target]
lean_lib CSQIT_CommonExpression where
  roots := #[`CSQIT_CommonExpression.CommonExpression]
