module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard19

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard08
open RamseyK4Certs.Eval.C4Common

def tasks_08_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(14,153,32,71,53,63), (14,157,32,67,53,66), (15,105,31,64,52,72), (15,106,32,64,53,72), (15,108,31,65,52,68), (15,109,32,65,53,68), (15,113,39,64,61,72), (15,116,39,65,61,68), (15,155,36,72,57,64), (15,156,36,68,57,65), (16,106,32,62,53,70), (16,107,33,62,54,70)]
public theorem thm_c4b_08_a : evalC4BlueList40 tasks_08_a 0 = 134294000596011254938767734684304281223335758675332320 := by decide +kernel
def tasks_08_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(16,108,33,65,54,68), (16,110,32,65,53,68), (16,112,37,62,60,70), (16,116,37,65,60,68), (16,154,34,70,55,62), (16,156,34,68,55,65), (17,105,31,63,52,71), (17,107,33,63,54,71), (17,109,33,65,54,68), (17,110,31,65,52,68), (17,111,38,63,59,71)]
public theorem thm_c4b_08_b : evalC4BlueList40 tasks_08_b 0 = 116381937864921272132348725422213206929993256556831361 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard08
