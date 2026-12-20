module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard20

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard25
open RamseyK4Certs.Eval.C4Common

def tasks_25_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(106,157,30,53,32,58), (107,110,36,39,57,61), (107,113,33,39,54,61), (107,116,30,39,58,61), (107,155,33,57,36,54), (107,156,30,57,36,58), (107,157,30,54,33,58), (108,112,31,35,52,56), (108,113,33,35,54,56), (108,154,31,59,38,52), (108,155,33,59,38,54)]
public theorem thm_c4b_25_a : evalC4BlueList40 tasks_25_a 0 = 101141470869963075067259735352900746294177385190775924 := by decide +kernel
def tasks_25_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(108,157,31,54,33,52), (109,111,32,34,53,55), (109,113,33,34,54,55), (109,153,32,60,37,53), (109,155,33,60,37,54), (109,157,32,54,33,53), (110,111,32,36,53,57), (110,112,31,36,52,57), (110,153,32,61,39,53), (110,154,31,61,39,52), (110,157,31,53,32,52)]
public theorem thm_c4b_25_b : evalC4BlueList40 tasks_25_b 0 = 62773000641637470816032399523120619106304371458207782 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard25
