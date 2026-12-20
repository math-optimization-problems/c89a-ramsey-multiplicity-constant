module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard11

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard14
open RamseyK4Certs.Eval.K4Common

def tasks_14_a : List (Nat × Nat × Nat × Nat) := [(95,115,161,176), (95,124,176,179), (95,126,176,181), (95,128,176,183), (96,114,160,175), (96,129,175,184)]
public theorem thm_k4_14_a : evalK4List20 tasks_14_a 0 = 18965507682931427088358368541793018564536421553552636157321172484096 := by decide +kernel
def tasks_14_b : List (Nat × Nat × Nat × Nat) := [(96,131,175,186), (96,133,175,188), (97,115,161,174), (97,130,174,185), (97,132,174,187), (97,134,174,189)]
public theorem thm_k4_14_b : evalK4List20 tasks_14_b 0 = 20862701493418085044899384677384454758770570179888385442636019793920 := by decide +kernel
def tasks_14_c : List (Nat × Nat × Nat × Nat) := [(98,119,167,170), (98,121,167,172), (98,123,167,178), (98,129,167,184), (99,120,166,171), (99,122,166,173)]
public theorem thm_k4_14_c : evalK4List20 tasks_14_c 0 = 19115781416892048921147524234573423886262861790631965283681390559232 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard14
