module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.LowerHK13_R0

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard11
open RamseyK4Certs.Eval.DiagCommon

def nodes_11_a : List Nat := [132, 133, 134, 135]
public theorem thm_diag_11_a : evalDiagListInl nodes_11_a 0 = 8181177123732980263756212276255424133176029472036655976 := by decide +kernel
def nodes_11_b : List Nat := [136, 137, 138, 139]
public theorem thm_diag_11_b : evalDiagListInl nodes_11_b 0 = 8104965773757091919692815886792711348244459347777418916 := by decide +kernel
def nodes_11_c : List Nat := [140, 141, 142, 143]
public theorem thm_diag_11_c : evalDiagListInl nodes_11_c 0 = 8159985966515617551164509767381979179688743423772219148 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard11
