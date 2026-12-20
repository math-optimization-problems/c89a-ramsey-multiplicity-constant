module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard11

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard15
open RamseyK4Certs.Eval.DiagCommon

def nodes_15_a : List Nat := [180, 181, 182, 183]
public theorem thm_diag_15_a : evalDiagListInl nodes_15_a 0 = 8159555021027313999751451156372725649447931610467047342 := by decide +kernel
def nodes_15_b : List Nat := [184, 185, 186, 187]
public theorem thm_diag_15_b : evalDiagListInl nodes_15_b 0 = 8095269062381262653757903365820427909312029774954459103 := by decide +kernel
def nodes_15_c : List Nat := [188, 189, 190, 191]
public theorem thm_diag_15_c : evalDiagListInl nodes_15_c 0 = 8148261986943609419784617016711780187610033375792753478 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard15
