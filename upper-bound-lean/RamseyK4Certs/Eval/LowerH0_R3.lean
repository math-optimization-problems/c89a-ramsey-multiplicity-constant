module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.EGShard14

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_R3
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK true 76 116 = 130627980430066533745373924708448 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_R3
