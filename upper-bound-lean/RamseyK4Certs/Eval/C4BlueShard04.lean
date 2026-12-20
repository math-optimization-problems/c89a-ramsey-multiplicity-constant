module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard08

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard04
open RamseyK4Certs.Eval.C4Common

def tasks_04_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(6,109,32,62,53,70), (6,110,32,64,53,72), (6,112,35,62,56,70), (6,113,35,64,56,72), (6,154,38,70,59,62), (6,155,38,72,59,64), (7,12,34,56,35,55), (7,13,35,57,36,56), (7,14,34,57,36,55), (7,108,35,68,56,65), (7,109,34,68,55,65), (7,110,36,68,57,65)]
public theorem thm_c4b_04_a : evalC4BlueList40 tasks_04_a 0 = 85976870650806736278931982193159471397102423381649258 := by decide +kernel
def tasks_04_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(7,116,30,68,58,65), (7,153,35,69,56,104), (7,154,34,69,55,104), (7,155,36,69,57,104), (7,157,30,69,58,104), (8,15,31,53,32,52), (8,16,32,54,33,53), (8,17,31,54,33,52), (8,111,32,67,53,66), (8,112,31,67,52,66), (8,113,33,67,54,66)]
public theorem thm_c4b_04_b : evalC4BlueList40 tasks_04_b 0 = 104744856636114825377429204294373897234192710913724819 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard04
