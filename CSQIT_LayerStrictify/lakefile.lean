import Lake
open Lake DSL

/-!
独立实验包：分层读法严格化（W1）。
无外部依赖（不用 Mathlib），工具链与主仓库一致（lean4:v4.29.0-rc6）。
不注册进主仓库 lakefile，不影响主构建。
-/

package CSQIT_LayerStrictify where
  version := v!"1.0.0"

@[default_target]
lean_lib CSQIT_LayerStrictify where
  roots := #[`CSQIT_LayerStrictify.LayerStrictify]
