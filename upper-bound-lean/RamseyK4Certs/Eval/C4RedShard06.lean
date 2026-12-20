module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard18

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard06
open RamseyK4Certs.Eval.C4Common

def tasks_06_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(9,112,36,60,37,57), (9,116,37,59,38,60), (10,11,39,69,61,104), (10,13,31,70,52,62), (10,16,34,70,55,62), (10,73,62,69,70,104), (10,105,31,55,34,52), (10,108,31,59,38,52), (10,110,31,61,39,52), (10,111,34,59,38,55), (10,113,34,61,39,55), (10,116,38,61,39,59)]
public theorem thm_c4r_06_a : evalC4RedList40 tasks_06_a 0 = 434097458717952427401055660037167500633722850892472901 := by decide +kernel
def tasks_06_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(11,14,32,71,53,63), (11,17,35,71,56,63), (11,73,63,69,71,104), (11,106,32,56,35,53), (11,109,32,60,37,53), (11,110,32,61,39,53), (11,112,35,60,37,56), (11,113,35,61,39,56), (11,116,37,61,39,60), (12,13,35,66,56,67), (12,14,34,66,55,67)]
public theorem thm_c4r_06_b : evalC4RedList40 tasks_06_b 0 = 399934279872691831088261121170322357084322474797580374 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard06
