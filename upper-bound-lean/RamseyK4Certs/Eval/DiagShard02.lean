module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard13

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard02
open RamseyK4Certs.Eval.DiagCommon

def nodes_02_a : List Nat := [24, 25, 26, 27]
public theorem thm_diag_02_a : evalDiagListInl nodes_02_a 0 = 8203786442784271548909725316086709627470652836002163937 := by decide +kernel
def nodes_02_b : List Nat := [28, 29, 30, 31]
public theorem thm_diag_02_b : evalDiagListInl nodes_02_b 0 = 8274995601236731393257471950242702780805870441148002247 := by decide +kernel
def nodes_02_c : List Nat := [32, 33, 34, 35]
public theorem thm_diag_02_c : evalDiagListInl nodes_02_c 0 = 8279413410284124032102056512633948566617425641648919634 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard02
