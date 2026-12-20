module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard00

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard03
open RamseyK4Certs.Eval.C4Common

def tasks_03_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(4,110,36,39,57,61), (4,113,33,39,54,61), (4,116,30,39,58,61), (4,155,33,57,36,54), (4,156,30,57,36,58), (4,157,30,54,33,58), (5,6,30,64,58,72), (5,9,37,72,60,64), (5,11,37,71,60,63), (5,12,34,64,55,72), (5,14,34,63,55,71), (5,15,31,64,52,72)]
public theorem thm_c4r_03_a : evalC4RedList40 tasks_03_a 0 = 435397999985722187037571531741314683705438721289591323 := by decide +kernel
def tasks_03_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(5,17,31,63,52,71), (5,73,63,72,64,71), (5,109,34,37,55,60), (5,112,31,37,52,60), (5,116,30,37,58,60), (5,154,31,55,34,52), (5,156,30,55,34,58), (5,157,30,52,31,58), (6,9,38,72,59,64), (6,10,38,70,59,62), (6,12,35,64,56,72)]
public theorem thm_c4r_03_b : evalC4RedList40 tasks_03_b 0 = 399440133972495307898458710392861809186181693410966306 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard03
