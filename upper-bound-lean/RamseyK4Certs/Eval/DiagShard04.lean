module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard15

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard04
open RamseyK4Certs.Eval.DiagCommon

def nodes_04_a : List Nat := [48, 49, 50, 51]
public theorem thm_diag_04_a : evalDiagListInl nodes_04_a 0 = 8207843742332625525829128230970586882313412138333264961 := by decide +kernel
def nodes_04_b : List Nat := [52, 53, 54, 55]
public theorem thm_diag_04_b : evalDiagListInl nodes_04_b 0 = 8316882222710047793436457607381985336418135847771725119 := by decide +kernel
def nodes_04_c : List Nat := [56, 57, 58, 59]
public theorem thm_diag_04_c : evalDiagListInl nodes_04_c 0 = 8218144718131166687345680075238217592848293500316576808 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard04
