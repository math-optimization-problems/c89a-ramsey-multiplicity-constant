module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard10

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard22
open RamseyK4Certs.Eval.C4Common

def tasks_22_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(98,191,23,29,45,51), (99,101,28,122,50,173), (99,103,28,120,50,171), (99,135,122,185,130,173), (99,137,120,185,130,171), (99,141,122,179,124,173), (99,143,120,179,124,171), (99,151,124,185,130,179), (99,158,120,173,122,171), (99,190,22,28,44,50), (100,102,29,117,51,168)]
public theorem thm_c4r_22_a : evalC4RedList40 tasks_22_a 0 = 309983704863969223097771793751231996860731697305705211 := by decide +kernel
def tasks_22_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(100,136,121,186,131,172), (100,140,117,186,131,168), (100,142,121,180,125,172), (100,146,117,180,125,168), (100,150,125,186,131,180), (100,159,117,172,121,168), (100,191,21,29,43,51), (101,103,28,118,50,169), (101,135,122,187,132,173), (101,139,118,187,132,169), (101,141,122,181,126,173)]
public theorem thm_c4r_22_b : evalC4RedList40 tasks_22_b 0 = 319471703969483638274119977086056859241545696923228149 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard22
