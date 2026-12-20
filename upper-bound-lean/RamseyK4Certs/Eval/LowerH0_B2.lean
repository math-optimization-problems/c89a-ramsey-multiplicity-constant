module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.EGShard15

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_B2
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK false 42 34 = 184402873901147029055451398382999 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_B2
