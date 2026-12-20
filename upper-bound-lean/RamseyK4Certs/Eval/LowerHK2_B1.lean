module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerH0_B0

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHK2_B1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hk2 : evalHK2RangeA false 132 60 0 = 230822764088775988302366220818351203474 := by decide +kernel

end RamseyK4Certs.Eval.LowerHK2_B1
