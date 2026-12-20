module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.LowerMacro

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard11
open RamseyK4Certs.Eval.K4Common

def tasks_11_a : List (Nat × Nat × Nat × Nat) := [(81,128,147,183), (81,134,147,189), (82,117,146,168), (82,125,146,180), (82,127,146,182), (82,129,146,184)]
public theorem thm_k4_11_a : evalK4List20 tasks_11_a 0 = 19332144911821379590878990451884075182472476703750116208107501649920 := by decide +kernel
def tasks_11_b : List (Nat × Nat × Nat × Nat) := [(83,118,145,169), (83,126,145,181), (83,128,145,183), (83,130,145,185), (84,119,144,170), (84,123,144,178)]
public theorem thm_k4_11_b : evalK4List20 tasks_11_b 0 = 18844729948270936379548057542541848932051352975561006896108516933632 := by decide +kernel
def tasks_11_c : List (Nat × Nat × Nat × Nat) := [(84,127,144,182), (84,131,144,186), (85,120,143,171), (85,124,143,179), (85,128,143,183), (85,132,143,187)]
public theorem thm_k4_11_c : evalK4List20 tasks_11_c 0 = 19343300251461707524899804683748444636003991975700000318416194895872 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard11
