module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard01

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard02
open RamseyK4Certs.Eval.C4Common

def tasks_02_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(3,8,30,67,58,66), (3,12,39,66,61,67), (3,13,37,66,60,67), (3,14,38,66,59,67), (3,15,39,65,61,68), (3,16,37,65,60,68), (3,17,38,65,59,68), (3,73,65,67,66,68), (3,105,30,37,58,60), (3,106,30,38,58,59), (3,107,30,39,58,61), (3,153,37,61,39,60)]
public theorem thm_c4r_02_a : evalC4RedList40 tasks_02_a 0 = 433997268177164517749138552026497983228210462131539093 := by decide +kernel
def tasks_02_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(3,154,38,61,39,59), (3,155,37,59,38,60), (4,5,30,63,58,71), (4,6,30,62,58,70), (4,10,39,70,61,62), (4,11,39,71,61,63), (4,13,36,62,57,70), (4,14,36,63,57,71), (4,16,33,62,54,70), (4,17,33,63,54,71), (4,73,62,71,63,70)]
public theorem thm_c4r_02_b : evalC4RedList40 tasks_02_b 0 = 398827082943570957286081661630504078999250925014135010 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard02
