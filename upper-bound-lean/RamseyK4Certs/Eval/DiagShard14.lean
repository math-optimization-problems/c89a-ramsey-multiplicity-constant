module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard10

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard14
open RamseyK4Certs.Eval.DiagCommon

def nodes_14_a : List Nat := [168, 169, 170, 171]
public theorem thm_diag_14_a : evalDiagListInl nodes_14_a 0 = 8164421911688649987230035211083407734851195155677856909 := by decide +kernel
def nodes_14_b : List Nat := [172, 173, 174, 175]
public theorem thm_diag_14_b : evalDiagListInl nodes_14_b 0 = 8224047619367920832671570973398812660324484321243628268 := by decide +kernel
def nodes_14_c : List Nat := [176, 177, 178, 179]
public theorem thm_diag_14_c : evalDiagListInl nodes_14_c 0 = 8196504557797804919606362956940628125147691571442577402 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard14
