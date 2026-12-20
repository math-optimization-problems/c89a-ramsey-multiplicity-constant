module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard25

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard00
open RamseyK4Certs.Eval.C4Common

def tasks_00_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,105,63,72,64,71), (0,106,62,72,64,70), (0,107,62,71,63,70), (0,108,63,68,65,71), (0,109,62,68,65,70), (0,110,64,68,65,72), (0,111,63,67,66,71), (0,112,62,67,66,70), (0,113,64,67,66,72), (0,116,65,67,66,68), (0,153,63,69,71,104), (0,154,62,69,70,104)]
public theorem thm_c4r_00_a : evalC4RedList40 tasks_00_a 0 = 434846643584962404481418092508035323005297989006004673 := by decide +kernel
def tasks_00_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,155,64,69,72,104), (0,156,65,69,68,104), (0,157,66,69,67,104), (1,136,19,47,25,41), (1,138,21,47,25,43), (1,140,23,47,25,45), (1,142,19,49,27,41), (1,144,21,49,27,43), (1,146,23,49,27,45), (1,148,21,45,23,43), (1,150,19,45,23,41)]
public theorem thm_c4r_00_b : evalC4RedList40 tasks_00_b 0 = 331675424652534975782562516308094827362340180436443178 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard00
