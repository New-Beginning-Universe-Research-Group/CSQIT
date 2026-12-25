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

/-! 净差层实验（第 29 轮，分支 exp/netdiff）：编织的「作用-反作用群体差」。
独立目录；不改上述任何库；零新增 axiom、零 sorry。
2026-12-25 合并进主线后纳入 default_target（净差层机检干净）。 -/
@[default_target]
lean_lib CSQIT_NetDiff where
  roots := #[
    `CSQIT_NetDiff.NetDiff,
    `CSQIT_NetDiff.AuditNetDiff
  ]

/-! 遗留层纳入构建（第 30 轮，2026-12-23）：Core/ 三层。
    已知边界（静态审计，见 knowledge.md）：本层含 2 条自定义 axiom
    （Core/W2/B_V_Naturalness.lean:406、:415）与 4 处真实 sorry
    （Core/W2/Models/FiniteWeavingExamples.lean:183/185/186/187）。
    纳入构建的目的是把边界钉成可核文件，不是把它们升格为 W1 成果。
    2026-12-25 合并口径：不进 default_target，保住「零 error 零 sorry
    只对默认目标成立」的干净表述；显式构建 lake build CSQIT_CoreLegacy。 -/
lean_lib CSQIT_CoreLegacy where
  roots := #[
    `Core.W1.AlgebraicCausality,
    `Core.W1.AmplitudeTheorems,
    `Core.W1.AxiomC_Independence,
    `Core.W1.AxiomD_Independence,
    `Core.W1.Axioms,
    `Core.W1.BasicModels,
    `Core.W1.BasicProperties,
    `Core.W1.CausalLattice,
    `Core.W1.CausalLatticeToAxiomA,
    `Core.W1.CausalSetCorrespondence,
    `Core.W1.CausalWeaving,
    `Core.W1.Consistency,
    `Core.W1.FoundationalGrowth,
    `Core.W1.GrowthToAxioms,
    `Core.W1.HierarchicalLevels,
    `Core.W1.HierarchicalWeaving,
    `Core.W1.Hierarchy,
    `Core.W1.Independence,
    `Core.W1.Models.FinModels,
    `Core.W1.ShellCapacityDerivation,
    `Core.W1.ThreeGroupHierarchy,
    `Core.W1.TwoAspectTheorems,
    `Core.W1.TwoAspectToSU2,
    `Core.W1.Unified,
    `Core.W1.WeavingStructure,
    `Core.W2.B_V_Naturalness,
    `Core.W2.ContinuumLimit,
    `Core.W2.Fin7Uniqueness,
    `Core.W2.GravityDerivation,
    `Core.W2.GroupRepresentationData,
    `Core.W2.GrowthAndSymmetry,
    `Core.W2.GrowthModel,
    `Core.W2.HDST,
    `Core.W2.HolographicIsomorphism,
    `Core.W2.Integration,
    `Core.W2.Models.EnhancedModels,
    `Core.W2.Models.FiniteWeavingExamples,
    `Core.W2.Models.PeriodicTable,
    `Core.W2.PhysicalConstants,
    `Core.W2.ScaleDynamics,
    `Core.W2.StrictDerivation,
    `Core.W2.Summary,
    `Core.W2.ThreeLocksDerivation,
    `Core.W2.TotalSubsetPrinciple,
    `Core.W3.AtomicOperations,
    `Core.W3.Core,
    `Core.W3.CyclicUniverse,
    `Core.W3.Models,
    `Core.W3.ObserverFormalization,
    `Core.W3.Summary,
    `Core.W3.UnifiedPicture,
    `Core.W3.Weaver,
  ]

/-! 遗留层纳入构建：Unified/（常数推导，11 模块）。
    2026-12-24 机检：11/11 通过，零 error。纳入目的是可核，不是升格。
    2026-12-25 合并口径：不进 default_target，显式构建。 -/
lean_lib CSQIT_UnifiedLegacy where
  roots := #[
    `Unified.Constants.CrossConsistency,
    `Unified.Constants.FineStructure,
    `Unified.Constants.Gravity,
    `Unified.Constants.Hubble,
    `Unified.Constants.LambdaCDM,
    `Unified.Interpretation,
    `Unified.Models.Conductivity,
    `Unified.Models.Electrostatics,
    `Unified.Models.Magnetism,
    `Unified.Models.PhaseStates,
    `Unified.Models.Transparency,
  ]

/-! 遗留层：DerivedLaws/（导出定律，25 模块）。
    2026-12-24 主线重写（a4011c1）后：单文件机检零错误零 sorry，
    完整构建 2034 jobs 通过。重写前的 293 条 error（Mathlib pin 迭代
    API 腐烂）已修复，失败清单存档于 audit_outputs/legacy_layers_status.md。
    2026-12-25 合并口径：不进 default_target，显式构建。 -/
lean_lib CSQIT_DerivedLaws where
  roots := #[
    `DerivedLaws.Chemistry.ChemicalBond,
    `DerivedLaws.Chemistry.IdealGas,
    `DerivedLaws.Chemistry.MassConservation,
    `DerivedLaws.Chemistry.PeriodicLaw,
    `DerivedLaws.Chemistry.ShellCapacity,
    `DerivedLaws.ClassicalMechanics.ConservationLaws,
    `DerivedLaws.ClassicalMechanics.Determinism,
    `DerivedLaws.ClassicalMechanics.LeastAction,
    `DerivedLaws.ClassicalMechanics.MomentumConservation,
    `DerivedLaws.Electromagnetism.CoulombLaw,
    `DerivedLaws.Quantum.PauliExclusion,
    `DerivedLaws.Quantum.SpinStatistics,
    `DerivedLaws.Quantum.Superposition,
    `DerivedLaws.Quantum.Uncertainty,
    `DerivedLaws.Quantum.Unitarity,
    `DerivedLaws.Spacetime.CausalStructure,
    `DerivedLaws.Spacetime.SpeedOfLight,
    `DerivedLaws.Spacetime.TimeArrow,
    `DerivedLaws.Thermodynamics.BoltzmannEntropy,
    `DerivedLaws.Thermodynamics.FirstLaw,
    `DerivedLaws.Thermodynamics.MaxwellRelations,
    `DerivedLaws.Thermodynamics.PastHypothesis,
    `DerivedLaws.Thermodynamics.SecondLaw,
    `DerivedLaws.Thermodynamics.ThirdLaw,
    `DerivedLaws.Thermodynamics.ZerothLaw,
  ]
