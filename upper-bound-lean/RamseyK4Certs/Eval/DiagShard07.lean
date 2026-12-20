module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard03

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard07
open RamseyK4Certs.Eval.DiagCommon

def nodes_07_a : List Nat := [84, 85, 86, 87]
public theorem thm_diag_07_a : evalDiagListInl nodes_07_a 0 = 8195127701933177164178622353593251059204511206632545738 := by decide +kernel
def nodes_07_b : List Nat := [88, 89, 90, 91]
public theorem thm_diag_07_b : evalDiagListInl nodes_07_b 0 = 8114714151727686800246816264030545620932823923276916982 := by decide +kernel
def nodes_07_c : List Nat := [92, 93, 94, 95]
public theorem thm_diag_07_c : evalDiagListInl nodes_07_c 0 = 8181786543147861039946658916123358766394977892468617858 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard07
