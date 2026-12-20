module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard17

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard25
open RamseyK4Certs.Eval.C4Common

def tasks_25_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(108,156,35,68,56,65), (109,110,32,65,53,68), (109,112,37,62,60,70), (109,116,37,65,60,68), (109,154,34,70,55,62), (109,156,34,68,55,65), (110,113,39,64,61,72), (110,116,39,65,61,68), (110,155,36,72,57,64), (110,156,36,68,57,65), (111,112,36,66,57,67)]
public theorem thm_c4r_25_a : evalC4RedList40 tasks_25_a 0 = 396073432296116841351314957814564326326748746839043653 := by decide +kernel
def tasks_25_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(111,113,34,66,55,67), (111,116,38,66,59,67), (111,153,32,71,53,63), (111,157,32,67,53,66), (112,113,35,66,56,67), (112,116,37,66,60,67), (112,154,31,70,52,62), (112,157,31,67,52,66), (113,116,39,66,61,67), (113,155,33,72,54,64), (113,157,33,67,54,66)]
public theorem thm_c4r_25_b : evalC4RedList40 tasks_25_b 0 = 399173702263308117877831987282071172782381315432044549 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard25
