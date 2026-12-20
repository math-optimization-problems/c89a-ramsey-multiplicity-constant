module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.LowerHK13_R1

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard09
open RamseyK4Certs.Eval.DiagCommon

def nodes_09_a : List Nat := [108, 109, 110, 111]
public theorem thm_diag_09_a : evalDiagListInl nodes_09_a 0 = 8335933538059244325917806727868359873016029250581548032 := by decide +kernel
def nodes_09_b : List Nat := [112, 113, 114, 115]
public theorem thm_diag_09_b : evalDiagListInl nodes_09_b 0 = 8247358797715060035611623428944411948037785454058882093 := by decide +kernel
def nodes_09_c : List Nat := [116, 117, 118, 119]
public theorem thm_diag_09_c : evalDiagListInl nodes_09_c 0 = 8222003470835996268418586125185825149090097404222809239 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard09
