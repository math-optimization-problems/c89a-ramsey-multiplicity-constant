module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.EGShard13

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_R2
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK true 42 34 = 290325882807536367279937281315336 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_R2
