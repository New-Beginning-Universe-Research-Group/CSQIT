/-
================================================================================
CSQIT_NetDiff 公理审计（实验层）
目的：逐条打印本层定理的内核依赖，确认只出现 propext / Classical.choice /
      Quot.sound，无自定义 axiom、无 sorryAx。
================================================================================ -/

import CSQIT_NetDiff.NetDiff

open CSQIT_NetDiff

#print axioms CSQIT_NetDiff.netDiff_self
#print axioms CSQIT_NetDiff.netDiff_eq_one_of_comm
#print axioms CSQIT_NetDiff.netDiff_eq_one
#print axioms CSQIT_NetDiff.amplitude_netDiff_eq_one
#print axioms CSQIT_NetDiff.output_netDiff_is_last
#print axioms CSQIT_NetDiff.input_channel_empty
#print axioms CSQIT_NetDiff.perm_netDiff_ne_one
#print axioms CSQIT_NetDiff.exists_ne_one_netDiff
