module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerH0_B3

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHK2_B0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hk2 : evalHK2RangeA false 60 0 0 = 227515185815356174660853660828958969434 := by decide +kernel

end RamseyK4Certs.Eval.LowerHK2_B0
