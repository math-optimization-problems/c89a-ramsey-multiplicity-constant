module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard08

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard15
open RamseyK4Certs.Eval.K4Common

def tasks_15_a : List (Nat × Nat × Nat × Nat) := [(99,124,166,179), (99,130,166,185), (100,117,165,168), (100,121,165,172), (100,125,165,180), (100,131,165,186)]
public theorem thm_k4_15_a : evalK4List20 tasks_15_a 0 = 19242849480388683266843121641437790695239460137745573224422549880320 := by decide +kernel
def tasks_15_b : List (Nat × Nat × Nat × Nat) := [(101,118,164,169), (101,122,164,173), (101,126,164,181), (101,132,164,187), (102,117,163,168), (102,119,163,170)]
public theorem thm_k4_15_b : evalK4List20 tasks_15_b 0 = 19975738479538760342548590741168143318603801345343360775334563676160 := by decide +kernel
def tasks_15_c : List (Nat × Nat × Nat × Nat) := [(102,127,163,182), (102,133,163,188), (103,118,162,169), (103,120,162,171), (103,128,162,183), (103,134,162,189)]
public theorem thm_k4_15_c : evalK4List20 tasks_15_c 0 = 18259724757504045018727671871447213568031499391079677411451253817344 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard15
