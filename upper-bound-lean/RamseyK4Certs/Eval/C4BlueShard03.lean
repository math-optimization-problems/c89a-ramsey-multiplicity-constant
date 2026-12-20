module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard25

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard03
open RamseyK4Certs.Eval.C4Common

def tasks_03_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(4,112,36,62,57,70), (4,153,39,71,61,63), (4,154,39,70,61,62), (5,7,30,55,34,58), (5,8,30,52,31,58), (5,10,31,55,34,52), (5,13,31,37,52,60), (5,16,34,37,55,60), (5,106,30,64,58,72), (5,107,30,63,58,71), (5,108,31,63,52,71), (5,110,31,64,52,72)]
public theorem thm_c4b_03_a : evalC4BlueList40 tasks_03_a 0 = 123912794687051676010619485809856220465711526152664151 := by decide +kernel
def tasks_03_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(5,111,34,63,55,71), (5,113,34,64,55,72), (5,153,37,71,60,63), (5,155,37,72,60,64), (6,7,30,56,35,58), (6,8,30,53,32,58), (6,11,32,56,35,53), (6,14,32,38,53,59), (6,17,35,38,56,59), (6,105,30,64,58,72), (6,107,30,62,58,70)]
public theorem thm_c4b_03_b : evalC4BlueList40 tasks_03_b 0 = 94925784473952222270266359382408353330723522356508201 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard03
