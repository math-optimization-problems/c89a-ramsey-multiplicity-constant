module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard01

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard05
open RamseyK4Certs.Eval.DiagCommon

def nodes_05_a : List Nat := [60, 61, 62, 63]
public theorem thm_diag_05_a : evalDiagListInl nodes_05_a 0 = 8385302730100041438223184329555929119584681213208858950 := by decide +kernel
def nodes_05_b : List Nat := [64, 65, 66, 67]
public theorem thm_diag_05_b : evalDiagListInl nodes_05_b 0 = 8297504353619591884150326383956138995410174801942700722 := by decide +kernel
def nodes_05_c : List Nat := [68, 69, 70, 71]
public theorem thm_diag_05_c : evalDiagListInl nodes_05_c 0 = 8299333916360044707541889689542328865359525916252972369 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard05
