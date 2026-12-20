module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard09

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard13
open RamseyK4Certs.Eval.DiagCommon

def nodes_13_a : List Nat := [156, 157, 158, 159]
public theorem thm_diag_13_a : evalDiagListInl nodes_13_a 0 = 8251180471114618972642147212690988302235758850022122134 := by decide +kernel
def nodes_13_b : List Nat := [160, 161, 162, 163]
public theorem thm_diag_13_b : evalDiagListInl nodes_13_b 0 = 8191630944665391310991614603458481036890794631523435316 := by decide +kernel
def nodes_13_c : List Nat := [164, 165, 166, 167]
public theorem thm_diag_13_c : evalDiagListInl nodes_13_c 0 = 8174518109818054279609562951461520310274604136615984338 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard13
