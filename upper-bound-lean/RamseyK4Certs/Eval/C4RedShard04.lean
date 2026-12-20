module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard07

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard04
open RamseyK4Certs.Eval.C4Common

def tasks_04_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(6,13,35,62,56,70), (6,15,32,64,53,72), (6,16,32,62,53,70), (6,73,62,72,64,70), (6,108,35,38,56,59), (6,111,32,38,53,59), (6,116,30,38,58,59), (6,153,32,56,35,53), (6,156,30,56,35,58), (6,157,30,53,32,58), (7,8,30,69,58,104), (7,9,36,69,57,104)]
public theorem thm_c4r_04_a : evalC4RedList40 tasks_04_a 0 = 430879286261235322343614160427136030210211472953506025 := by decide +kernel
def tasks_04_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(7,10,34,69,55,104), (7,11,35,69,56,104), (7,15,36,68,57,65), (7,16,34,68,55,65), (7,17,35,68,56,65), (7,73,65,69,68,104), (7,105,30,55,34,58), (7,106,30,56,35,58), (7,107,30,57,36,58), (7,111,34,57,36,55), (7,112,35,57,36,56)]
public theorem thm_c4r_04_b : evalC4RedList40 tasks_04_b 0 = 398067051112284468018986717731046496940222768858441621 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard04
