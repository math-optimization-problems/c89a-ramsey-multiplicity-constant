module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard30

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard07
open RamseyK4Certs.Eval.C4Common

def tasks_07_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(12,15,39,64,61,72), (12,73,64,67,66,72), (12,107,33,39,54,61), (12,108,33,35,54,56), (12,109,33,34,54,55), (12,153,35,61,39,56), (12,154,34,61,39,55), (12,156,34,56,35,55), (13,14,36,66,57,67), (13,16,37,62,60,70), (13,73,62,67,66,70), (13,105,31,37,52,60)]
public theorem thm_c4r_07_a : evalC4RedList40 tasks_07_a 0 = 433872300760523183846839231730788387555472511475407519 := by decide +kernel
def tasks_07_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(13,108,31,35,52,56), (13,110,31,36,52,57), (13,153,35,60,37,56), (13,155,36,60,37,57), (13,156,35,57,36,56), (14,17,38,63,59,71), (14,73,63,67,66,71), (14,106,32,38,53,59), (14,109,32,34,53,55), (14,110,32,36,53,57), (14,154,34,59,38,55)]
public theorem thm_c4r_07_b : evalC4RedList40 tasks_07_b 0 = 397235148362139323206657455841563947550119130922359307 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard07
