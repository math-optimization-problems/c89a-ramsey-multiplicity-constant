module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard06

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard05
open RamseyK4Certs.Eval.C4Common

def tasks_05_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(8,116,30,67,58,66), (8,153,32,69,53,104), (8,154,31,69,52,104), (8,155,33,69,54,104), (8,156,30,69,58,104), (9,13,36,60,37,57), (9,14,36,59,38,57), (9,16,33,60,37,54), (9,17,33,59,38,54), (9,105,37,72,60,64), (9,106,38,72,59,64), (9,110,36,72,57,64)]
public theorem thm_c4b_05_a : evalC4BlueList40 tasks_05_a 0 = 124872946376007087770610965949185116284812140678166047 := by decide +kernel
def tasks_05_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(9,113,33,72,54,64), (9,153,37,69,60,104), (9,154,38,69,59,104), (9,156,36,69,57,104), (9,157,33,69,54,104), (10,12,34,61,39,55), (10,14,34,59,38,55), (10,15,31,61,39,52), (10,17,31,59,38,52), (10,106,38,70,59,62), (10,107,39,70,61,62)]
public theorem thm_c4b_05_b : evalC4BlueList40 tasks_05_b 0 = 94877028918120012026672256999836195370386782754431560 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard05
