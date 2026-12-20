module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard05

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard02
open RamseyK4Certs.Eval.C4Common

def tasks_02_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(3,5,30,37,58,60), (3,6,30,38,58,59), (3,9,37,59,38,60), (3,10,38,61,39,59), (3,11,37,61,39,60), (3,108,38,65,59,68), (3,109,37,65,60,68), (3,110,39,65,61,68), (3,111,38,66,59,67), (3,112,37,66,60,67), (3,113,39,66,61,67), (3,156,30,68,58,65)]
public theorem thm_c4b_02_a : evalC4BlueList40 tasks_02_a 0 = 99173577372094425901418129388657966954388576926153989 := by decide +kernel
def tasks_02_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(3,157,30,67,58,66), (4,7,30,57,36,58), (4,8,30,54,33,58), (4,9,33,57,36,54), (4,12,33,39,54,61), (4,15,36,39,57,61), (4,105,30,63,58,71), (4,106,30,62,58,70), (4,108,33,63,54,71), (4,109,33,62,54,70), (4,111,36,63,57,71)]
public theorem thm_c4b_02_b : evalC4BlueList40 tasks_02_b 0 = 129831713096310800821743082356579798013156012771876456 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard02
