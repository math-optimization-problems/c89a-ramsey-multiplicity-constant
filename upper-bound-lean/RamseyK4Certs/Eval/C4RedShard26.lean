module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard21

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard26
open RamseyK4Certs.Eval.C4Common

def tasks_26_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(116,156,30,68,58,65), (116,157,30,67,58,66), (135,137,24,130,46,185), (135,139,24,132,46,187), (135,141,18,122,40,173), (135,149,18,132,40,187), (135,151,18,130,40,185), (135,158,24,122,46,173), (135,162,18,183,40,128), (135,176,24,183,46,128), (136,138,25,129,47,184)]
public theorem thm_c4r_26_a : evalC4RedList40 tasks_26_a 0 = 327188933797291857638688644006656542989344726859676032 := by decide +kernel
def tasks_26_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(136,140,25,131,47,186), (136,142,19,121,41,172), (136,150,19,131,41,186), (136,152,19,129,41,184), (136,159,25,121,47,172), (136,163,19,182,41,127), (136,177,25,182,47,127), (137,139,24,134,46,189), (137,143,20,120,42,171), (137,147,20,134,42,189), (137,151,20,130,42,185)]
public theorem thm_c4r_26_b : evalC4RedList40 tasks_26_b 0 = 305135032646470228791482560381967064880090643266105947 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard26
