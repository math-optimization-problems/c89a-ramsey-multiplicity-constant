module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.DiagShard02

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard06
open RamseyK4Certs.Eval.DiagCommon

def nodes_06_a : List Nat := [72, 73, 74, 75]
public theorem thm_diag_06_a : evalDiagListInl nodes_06_a 0 = 8278775746031993741843821558881491204114210315532656652 := by decide +kernel
def nodes_06_b : List Nat := [76, 77, 78, 79]
public theorem thm_diag_06_b : evalDiagListInl nodes_06_b 0 = 8049428893800595034814759481928851723075033243777778600 := by decide +kernel
def nodes_06_c : List Nat := [80, 81, 82, 83]
public theorem thm_diag_06_c : evalDiagListInl nodes_06_c 0 = 8194503608566546615828155169743023531426772800232265626 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard06
