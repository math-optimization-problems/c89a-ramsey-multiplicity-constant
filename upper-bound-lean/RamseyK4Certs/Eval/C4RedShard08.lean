module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard24

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard08
open RamseyK4Certs.Eval.C4Common

def tasks_08_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(14,155,36,59,38,57), (14,156,34,57,36,55), (15,16,32,65,53,68), (15,17,31,65,52,68), (15,73,64,68,65,72), (15,107,36,39,57,61), (15,111,32,36,53,57), (15,112,31,36,52,57), (15,153,32,61,39,53), (15,154,31,61,39,52), (15,157,31,53,32,52), (16,17,33,65,54,68)]
public theorem thm_c4r_08_a : evalC4RedList40 tasks_08_a 0 = 435893520515544356290001268334585183848990741533303496 := by decide +kernel
def tasks_08_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(16,73,62,68,65,70), (16,105,34,37,55,60), (16,111,32,34,53,55), (16,113,33,34,54,55), (16,153,32,60,37,53), (16,155,33,60,37,54), (16,157,32,54,33,53), (17,73,63,68,65,71), (17,106,35,38,56,59), (17,112,31,35,52,56), (17,113,33,35,54,56)]
public theorem thm_c4r_08_b : evalC4RedList40 tasks_08_b 0 = 396873236102523635180865620851995323811701528286287393 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard08
