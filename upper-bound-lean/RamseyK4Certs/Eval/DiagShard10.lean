module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.LowerHK13_B0

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard10
open RamseyK4Certs.Eval.DiagCommon

def nodes_10_a : List Nat := [120, 121, 122, 123]
public theorem thm_diag_10_a : evalDiagListInl nodes_10_a 0 = 8176226566773996160697326942489877341743618499400236262 := by decide +kernel
def nodes_10_b : List Nat := [124, 125, 126, 127]
public theorem thm_diag_10_b : evalDiagListInl nodes_10_b 0 = 8150311603481658866112320163410212821454860150145131274 := by decide +kernel
def nodes_10_c : List Nat := [128, 129, 130, 131]
public theorem thm_diag_10_c : evalDiagListInl nodes_10_c 0 = 8030537661424221416639096210610080086427851753954212763 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard10
