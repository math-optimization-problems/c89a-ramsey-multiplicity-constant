module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard14

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard03
open RamseyK4Certs.Eval.DiagCommon

def nodes_03_a : List Nat := [36, 37, 38, 39]
public theorem thm_diag_03_a : evalDiagListInl nodes_03_a 0 = 8325733883402858961466800575590455743651989802712155248 := by decide +kernel
def nodes_03_b : List Nat := [40, 41, 42, 43]
public theorem thm_diag_03_b : evalDiagListInl nodes_03_b 0 = 8075098743335747000576247083845523010947220042577018087 := by decide +kernel
def nodes_03_c : List Nat := [44, 45, 46, 47]
public theorem thm_diag_03_c : evalDiagListInl nodes_03_c 0 = 8184362258360849474778783817327657422944974208488870259 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard03
