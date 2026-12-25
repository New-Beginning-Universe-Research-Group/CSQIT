import Lake
open Lake DSL

package CSQIT_W1 where
  version := v!"13.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "6fc4d4f887b81826d7e577d31ff43075f0833dc9"

/-! 第八轮任务 2：全量构建验收。

roots 已扩展到 CSQIT_W1/ 下的全部模块（31 个 .lean），包括此前
不在构建内的检验文件（IndependenceCheck、AxiomAudit、
CurvatureEnergyRefutation）与修复后的 GenerationBridge 墓碑、
TheoryFoundations（纯注释）。

排除项（不参与构建，原因见 BOUNDARIES §8）：
  · GenerationBridge_legacy.lean.disabled —— 原 GB 1948 行残骸，
    从未编译通过，扩展名非 .lean，Lake 不识别。 -/

@[default_target]
lean_lib CSQIT_W1 where
  roots := #[
    `CSQIT_W1.Foundation,
    `CSQIT_W1.GroupTheoreticOrigin,
    `CSQIT_W1.MinimalCost,
    `CSQIT_W1.AttractorPrototype,
    `CSQIT_W1.PhysicalPredictions,
    `CSQIT_W1.CompilerAxioms,
    `CSQIT_W1.CoreCollapse,
    `CSQIT_W1.AxiomIndependence,
    `CSQIT_W1.AxiomDerivation,
    `CSQIT_W1.QuantumCorrection,
    `CSQIT_W1.ObserverLayering,
    `CSQIT_W1.PhysicalConnect,
    `CSQIT_W1.WeaverPopulation,
    `CSQIT_W1.AlgebraicTimeCircle,
    `CSQIT_W1.GenerationBridge,
    `CSQIT_W1.TheoryFoundations,
    `CSQIT_W1.SequenceStructure,
    `CSQIT_W1.TwoAdicStructure,
    `CSQIT_W1.TopologicalTime,
    `CSQIT_W1.QuantumTimeCircle,
    `CSQIT_W1.TwoAspect,
    `CSQIT_W1.TwoAspectNoFinite,
    `CSQIT_W1.CrossConsistency,
    `CSQIT_W1.Declaration,
    `CSQIT_W1.AxionDarkEnergy,
    `CSQIT_W1.GravitationalAnomaly,
    `CSQIT_W1.CSQITWeaver,
    `CSQIT_W1.Main,
    `CSQIT_W1.IndependenceCheck,
    `CSQIT_W1.SolsAnyFamilies,
    `CSQIT_W1.CurvatureEnergyRefutation,
    `CSQIT_W1.AxiomAudit
  ]

/-! 增强公理体系（v11.2.8 全量移植）。
独立上层模块，与 CSQIT_W1 并存；不修改 CSQIT_W1 任何文件。 -/
@[default_target]
lean_lib CSQIT_Enhanced where
  roots := #[
    `CSQIT_Enhanced.Axioms,
    `CSQIT_Enhanced.EnhancedModels,
    `CSQIT_Enhanced.PeriodicTable,
    `CSQIT_Enhanced.Bridge,
    `CSQIT_Enhanced.AxiomAuditEnhanced,
    `CSQIT_Enhanced.EvolutionFaithfulness
  ]

/-! 第一代（V1.0 → V7.1.1）→ v23 接口检验。
独立目录；不改 CSQIT_W1 / CSQIT_Enhanced 任何文件；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_V1Bridge where
  roots := #[
    `CSQIT_V1Bridge.OrderAndFixedPoint,
    `CSQIT_V1Bridge.OrderAndAction,
    `CSQIT_V1Bridge.CausalAmplitudeLayer,
    `CSQIT_V1Bridge.CausalLayerSharpening,
    `CSQIT_V1Bridge.LayerWitness,
    `CSQIT_V1Bridge.StructuralLimits,
    `CSQIT_V1Bridge.CausalSetWitness,
    `CSQIT_V1Bridge.NonTotalModel,
    `CSQIT_V1Bridge.PowerStructure,
    `CSQIT_V1Bridge.GaugeAndEndo,
    `CSQIT_V1Bridge.OperadImpossibility,
    `CSQIT_V1Bridge.AxiomCClassification,
    `CSQIT_V1Bridge.ColoredOperadNoGo,
    `CSQIT_V1Bridge.GeneralModelClassification,
    `CSQIT_V1Bridge.OrderRigidity,
    `CSQIT_V1Bridge.FiniteSeparation,
    `CSQIT_V1Bridge.OrderUniqueness,
    `CSQIT_V1Bridge.AmplitudeStructure,
    `CSQIT_V1Bridge.LayerIndependence,
    `CSQIT_V1Bridge.AmplitudeRigidity,
    `CSQIT_V1Bridge.AxiomCRigidity,
    `CSQIT_V1Bridge.FreeModel,
    `CSQIT_V1Bridge.V23Interface,
    `CSQIT_V1Bridge.OrderMaximality
  ]

/-! 分层 AxiomC 塔（设计候选）。
独立目录；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge 任何文件；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_LayerTower where
  roots := #[
    `CSQIT_LayerTower.Tower,
    `CSQIT_LayerTower.Top,
    `CSQIT_LayerTower.AxiomCMaximality,
    `CSQIT_LayerTower.Potential
  ]

/-! 层级切口探索（第 25 轮）。
独立目录；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge 任何文件；
零新增 axiom、零 sorry。仅落地已能证的部分。 -/
@[default_target]
lean_lib CSQIT_LayerCuts where
  roots := #[
    `CSQIT_LayerCuts.Cuts
  ]

/-! 振幅结构定理桥（第二十六轮）：G38/G39 的结构化。
独立目录；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge 任何文件；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_Bridge where
  roots := #[
    `CSQIT_Bridge.AmplitudeSemigroup
  ]

/-! 编织路径桥（第二十七轮）：v11.2.8 `structure Weave` 的独立重建与判定。
独立目录；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge /
CSQIT_LayerTower / CSQIT_LayerCuts 任何文件；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_WeaveBridge where
  roots := #[
    `CSQIT_WeaveBridge.WeaveCore,
    `CSQIT_WeaveBridge.Independence
  ]

/-! 时间尺度判定（第 28 轮）：时间是尺度还是维度 + 螺旋 S¹ × ℝ_{>0}。
独立目录；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge /
CSQIT_LayerTower / CSQIT_LayerCuts / CSQIT_WeaveBridge 任何文件；
零新增 axiom、零 sorry。 -/
/-! 附录重建（黑洞热力学）。
独立目录；依赖 CSQIT_W1.Foundation；零新增 axiom、零 sorry。
原归档 Appendices/ 从未进入构建（lakefile 无对应根），本次补编译并修正失实表述。 -/
@[default_target]
lean_lib CSQIT_Appendices where
  roots := #[
    `CSQIT_Appendices.AppendixD.BlackHoleThermo
  ]

@[default_target]
lean_lib CSQIT_TimeScale where
  roots := #[
    `CSQIT_TimeScale.Scale,
    `CSQIT_TimeScale.Spiral,
    `CSQIT_TimeScale.Verdict,
    `CSQIT_TimeScale.GapScale,
    `CSQIT_TimeScale.MulIndex,
    `CSQIT_TimeScale.PowerLaw,
    `CSQIT_TimeScale.Flow
  ]

/-! 尺度—因果熵桥（2026-12-23）：约束机制随尺度分层的形式化。
独立目录；只依赖 Mathlib；不改 CSQIT_W1 / CSQIT_Enhanced / CSQIT_V1Bridge /
CSQIT_LayerTower / CSQIT_LayerCuts / CSQIT_WeaveBridge 任何文件；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_ScaleEntropy where
  roots := #[
    `CSQIT_ScaleEntropy.ScaleEntropy
  ]

/-! 乘法尺度阶梯（2026-12-23）：线性表与乘法群矛盾的修复。
独立目录；只依赖 Mathlib；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_ScaleLadder where
  roots := #[
    `CSQIT_ScaleLadder.ScaleLadder
  ]

/-! 同个体不同塔（2026-12-23）：塔依赖组织方式的形式化。
独立目录；依赖 Mathlib 与 CSQIT_ScaleEntropy；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_TowerVariety where
  roots := #[
    `CSQIT_TowerVariety.TowerVariety
  ]

/-! 生物可逆 vs 因果单调（2026-12-23）：双结构模型的形式化。
独立目录；依赖 Mathlib 与 CSQIT_ScaleEntropy；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_BioCausal where
  roots := #[
    `CSQIT_BioCausal.BioCausal
  ]

/-! 熵-能量对应第一阶段（2026-12-23）：相位旋转 = 保振幅演化。
独立目录；依赖 Core.W1.AmplitudeTheorems 与 CSQIT_ScaleEntropy；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_EnergyFrequency where
  roots := #[
    `CSQIT_EnergyFrequency.EnergyFrequency
  ]

/-! 观测与因果接口（2026-12-24）：回放事件、关联不变、观测通道。
独立目录；依赖 Mathlib、CSQIT_ScaleEntropy 与 CSQIT_Observation 内部；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_Observation where
  roots := #[
    `CSQIT_Observation.ReplayEvent,
    `CSQIT_Observation.CorrelationInvariance,
    `CSQIT_Observation.ObservationChannel
  ]

/-! 熵-能量对应第二阶段（2026-12-25）：温度与能量两只手握上。
独立目录；依赖 Mathlib、CSQIT_ScaleEntropy 与 CSQIT_EnergyFrequency；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_EntropyEnergy where
  roots := #[
    `CSQIT_EntropyEnergy.EntropyEnergy
  ]

/-! 模型二分：有限/无限分界（2026-12-25）：P-09 第二道关口的形式化面。
独立目录；依赖 Mathlib、CSQIT_ScaleEntropy 与 CSQIT_EntropyEnergy；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_Dichotomy where
  roots := #[
    `CSQIT_Dichotomy.ModelDichotomy
  ]

/-! 未机检目录纳入构建（2026-12-23，用户拍板「开始」）：
Core/（52 文件）、Unified/（11 文件）、DerivedLaws/（25 文件）。
零破坏纪律：不进 default_target、不改任何既有文件、不碰 tag。
目的：把静态审计标为「未机检」的声明全部拉进机检，如实记录
编译结果（含既有 sorry 与 axiom），不美化、不硬凑。 -/
lean_lib Core where
  globs := #[.submodules `Core]

lean_lib Unified where
  globs := #[.submodules `Unified]

lean_lib DerivedLaws where
  globs := #[.submodules `DerivedLaws]

/-! 温度的离散定义（2026-12-25）：P-09 第一道关口的形式化面。
独立目录；依赖 Mathlib、CSQIT_ScaleEntropy 与 CSQIT_EntropyEnergy；
零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_Temperature where
  roots := #[
    `CSQIT_Temperature.Temperature
  ]

/-! 量纲化架桥（2026-12-25）：P-09 第一道关口的量纲面。
独立目录；依赖 Mathlib、CSQIT_ScaleEntropy、CSQIT_EnergyFrequency、
CSQIT_EntropyEnergy 与 CSQIT_Temperature；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_Dimensions where
  roots := #[
    `CSQIT_Dimensions.DimensionBridge
  ]

/-! N↔宇宙时映射（2026-12-25）：P-01 判伪口径可执行化的形式化面。
独立目录；依赖 Mathlib；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_CosmicTime where
  roots := #[
    `CSQIT_CosmicTime.CosmicTimeMap,
    `CSQIT_CosmicTime.Witness
  ]

/-! 判伪核对单（2026-12-25）：P-01 判伪口径 A/B 的完整机械动作面。
独立目录；依赖 Mathlib 与 CSQIT_CosmicTime；零新增 axiom、零 sorry。 -/
@[default_target]
lean_lib CSQIT_Falsification where
  roots := #[
    `CSQIT_Falsification.Checklist,
    `CSQIT_Falsification.Witnesses
  ]
