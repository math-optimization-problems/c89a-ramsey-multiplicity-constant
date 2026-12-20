module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard26

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard31
open RamseyK4Certs.Eval.C4Common

def tasks_31_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(159,175,27,160,49,114), (159,177,25,160,47,114), (162,164,28,118,50,169), (162,166,28,120,50,171), (162,174,28,134,50,189), (162,176,28,128,50,183), (163,165,29,117,51,168), (163,167,29,119,51,170), (163,175,29,133,51,188), (163,177,29,127,51,182), (164,166,28,122,50,173)]
public theorem thm_c4r_31_a : evalC4RedList40 tasks_31_a 0 = 311518125008636431246858070976699564671358260274156535 := by decide +kernel
def tasks_31_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(164,174,28,132,50,187), (164,176,28,126,50,181), (165,167,29,121,51,172), (165,175,29,131,51,186), (165,177,29,125,51,180), (166,174,28,130,50,185), (166,176,28,124,50,179), (167,175,29,129,51,184), (167,177,29,123,51,178), (174,176,28,115,50,161), (175,177,29,114,51,160)]
public theorem thm_c4r_31_b : evalC4RedList40 tasks_31_b 0 = 306853812470030118722961478412653533527074696272572993 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard31
