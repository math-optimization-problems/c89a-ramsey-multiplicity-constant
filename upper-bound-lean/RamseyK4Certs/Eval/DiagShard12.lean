module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard08

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard12
open RamseyK4Certs.Eval.DiagCommon

def nodes_12_a : List Nat := [144, 145, 146, 147]
public theorem thm_diag_12_a : evalDiagListInl nodes_12_a 0 = 8175766769861425959158607680333356539943311398131796392 := by decide +kernel
def nodes_12_b : List Nat := [148, 149, 150, 151]
public theorem thm_diag_12_b : evalDiagListInl nodes_12_b 0 = 8079880184720677324775414925442166054435207157844564458 := by decide +kernel
def nodes_12_c : List Nat := [152, 153, 154, 155]
public theorem thm_diag_12_c : evalDiagListInl nodes_12_c 0 = 8214141565650790732684428559896108981700064511530950503 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard12
