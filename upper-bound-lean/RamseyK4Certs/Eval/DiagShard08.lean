module

public import RamseyK4Certs.Eval.DiagCommon
import RamseyK4Certs.Eval.LowerHK13_B1

@[expose] public section

namespace RamseyK4Certs.Eval.DiagShard08
open RamseyK4Certs.Eval.DiagCommon

def nodes_08_a : List Nat := [96, 97, 98, 99]
public theorem thm_diag_08_a : evalDiagListInl nodes_08_a 0 = 8183725680573888564212089006847950442645279238779474161 := by decide +kernel
def nodes_08_b : List Nat := [100, 101, 102, 103]
public theorem thm_diag_08_b : evalDiagListInl nodes_08_b 0 = 8159546094484818094795304650375028871357279193869576598 := by decide +kernel
def nodes_08_c : List Nat := [104, 105, 106, 107]
public theorem thm_diag_08_c : evalDiagListInl nodes_08_c 0 = 8301705792919152841196952427854945505103941562789041727 := by decide +kernel

end RamseyK4Certs.Eval.DiagShard08
