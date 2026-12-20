module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerH0_B2

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHK2_R1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hk2 : evalHK2RangeA true 132 60 0 = 322391220552746440027492899596978900640 := by decide +kernel

end RamseyK4Certs.Eval.LowerHK2_R1
