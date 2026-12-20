module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard14

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard19
open RamseyK4Certs.Eval.C4Common

def tasks_19_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(92,144,127,131,182,186), (92,146,127,129,182,184), (92,148,121,127,172,182), (92,165,121,186,131,172), (92,167,121,184,129,172), (92,175,129,186,131,184), (92,191,19,47,25,41), (93,95,24,183,46,128), (93,103,18,183,40,128), (93,143,128,132,183,187), (93,145,128,130,183,185)]
public theorem thm_c4r_19_a : evalC4RedList40 tasks_19_a 0 = 337641944042766290654171418844519690932115590816223703 := by decide +kernel
def tasks_19_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(93,147,122,128,173,183), (93,164,122,187,132,173), (93,166,122,185,130,173), (93,174,130,187,132,185), (93,190,18,46,24,40), (94,96,29,114,51,160), (94,98,29,123,51,178), (94,100,29,125,51,180), (94,102,29,127,51,182), (94,142,123,180,125,178), (94,144,123,182,127,178)]
public theorem thm_c4r_19_b : evalC4RedList40 tasks_19_b 0 = 308315016532279059033240754914777797060066419410924492 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard19
