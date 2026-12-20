module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard16

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard24
open RamseyK4Certs.Eval.C4Common

def tasks_24_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(105,111,34,63,55,71), (105,113,34,64,55,72), (105,153,37,71,60,63), (105,155,37,72,60,64), (106,107,30,62,58,70), (106,109,32,62,53,70), (106,110,32,64,53,72), (106,112,35,62,56,70), (106,113,35,64,56,72), (106,154,38,70,59,62), (106,155,38,72,59,64)]
public theorem thm_c4r_24_a : evalC4RedList40 tasks_24_a 0 = 398823651873321944467093814783970892588253514577515375 := by decide +kernel
def tasks_24_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(107,108,33,63,54,71), (107,109,33,62,54,70), (107,111,36,63,57,71), (107,112,36,62,57,70), (107,153,39,71,61,63), (107,154,39,70,61,62), (108,109,33,65,54,68), (108,110,31,65,52,68), (108,111,38,63,59,71), (108,116,38,65,59,68), (108,153,35,71,56,63)]
public theorem thm_c4r_24_b : evalC4RedList40 tasks_24_b 0 = 397462625915247993492878984424022517699730927720202840 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard24
