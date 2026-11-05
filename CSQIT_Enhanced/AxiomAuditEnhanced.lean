import CSQIT_Enhanced.Axioms
import CSQIT_Enhanced.EnhancedModels
import CSQIT_Enhanced.Bridge

/-! ============================================================================
   CSQIT_Enhanced 全量 #print axioms 审计
   用途：把新模块全部定理/实例的依赖公理落盘，确认只有
   propext / Classical.choice / Quot.sound（或"不依赖任何公理"）。
   ============================================================================ -/

#print axioms CSQIT_Enhanced.Models.finite_evolve_tradeoff
#print axioms CSQIT_Enhanced.Models.finite_evolve_tradeoff_strict
#print axioms CSQIT_Enhanced.Models.cyclicAmplitude_norm_one
#print axioms CSQIT_Enhanced.Models.cyclicAmplitude_comp_rule
#print axioms CSQIT_Enhanced.Models.cyclicAmplitude_injective
#print axioms CSQIT_Enhanced.Models.fin8_amplitude_double_periodic
#print axioms CSQIT_Enhanced.Models.fin8_nonunitary_amplitude_injective
#print axioms CSQIT_Enhanced.Models.fin8_nonunitary_amplitude_not_unitary
#print axioms CSQIT_Enhanced.Models.fin8_nonunitary_info_degree_gt_one
#print axioms CSQIT_Enhanced.Models.fin8_nonunitary_no_comp_rule
#print axioms CSQIT_Enhanced.Models.nat_future_infinite
#print axioms CSQIT_Enhanced.Models.nat_amplitude_comp_rule
#print axioms CSQIT_Enhanced.Models.nat_amplitude_injective
#print axioms CSQIT_Enhanced.Models.nat_amplitude_not_unitary
#print axioms CSQIT_Enhanced.Models.natPartialModel_broken_future
#print axioms CSQIT_Enhanced.Models.natPartialModel_broken_norm_one
#print axioms CSQIT_Enhanced.Models.fin7_theory_exists
#print axioms CSQIT_Enhanced.Models.nat_partial_theory_exists
#print axioms CSQIT_Enhanced.AxiomA_to_AxiomA'
#print axioms CSQIT_Enhanced.op_weaving_multi
#print axioms CSQIT_Enhanced.amplitude_injective'
#print axioms CSQIT_Enhanced.lt_irrefl
#print axioms CSQIT_Enhanced.axiomK_entropy_constant_on_past
#print axioms CSQIT_Enhanced.base_input_empty
#print axioms CSQIT_Enhanced.base_weaving_vacuous
#print axioms CSQIT_Enhanced.base_weaving_premise_never
#print axioms CSQIT_Enhanced.enhanced_input_empty
#print axioms CSQIT_Enhanced.enhanced_weaving_vacuous
#print axioms CSQIT_Enhanced.enhanced_weaving_premise_never
#print axioms CSQIT_Enhanced.fin7_opweaving_premise_witness
#print axioms CSQIT_Enhanced.fin7_opweaving_conclusion_witness
#print axioms CSQIT_Enhanced.fin7_opweaving_nonvacuous
#print axioms CSQIT_Enhanced.compilerOfAxiomA
#print axioms CSQIT_Enhanced.instCompilerOfAxiomA
#print axioms CSQIT_Enhanced.projection_fields_eq
#print axioms CSQIT_Enhanced.projection_drops_output
