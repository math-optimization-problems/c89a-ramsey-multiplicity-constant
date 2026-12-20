module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard12

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard01
open RamseyK4Certs.Eval.DiagCommon

def nodes_01_a : List Nat := [12, 13, 14, 15]
public theorem thm_diag_01_a : evalDiagListInl nodes_01_a 0 = 8310844798721450416102923602952908765942813910921139490 := by decide +kernel
def nodes_01_b : List Nat := [16, 17, 18, 19]
public theorem thm_diag_01_b : evalDiagListInl nodes_01_b 0 = 8178877303738839076401599747930694300328036049773723060 := by decide +kernel
def nodes_01_c : List Nat := [20, 21, 22, 23]
public theorem thm_diag_01_c : evalDiagListInl nodes_01_c 0 = 8094715200594610545218803215009184862567800381747710209 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard01
