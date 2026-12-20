module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard04

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard00
open RamseyK4Certs.Eval.DiagCommon

def nodes_00_a : List Nat := [0, 1, 2, 3]
public theorem thm_diag_00_a : evalDiagListInl nodes_00_a 0 = 8279297651949592136012002392469976184964103280414004308 := by decide +kernel
def nodes_00_b : List Nat := [4, 5, 6, 7]
public theorem thm_diag_00_b : evalDiagListInl nodes_00_b 0 = 8286429971728563332384232375162956286473289986072781836 := by decide +kernel
def nodes_00_c : List Nat := [8, 9, 10, 11]
public theorem thm_diag_00_c : evalDiagListInl nodes_00_c 0 = 8276258975583970767298062825234788521461710212774280468 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard00
