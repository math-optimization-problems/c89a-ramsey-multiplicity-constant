module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerH0_B1

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHK2_R0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hk2 : evalHK2RangeA true 60 0 0 = 317766744448277640155851378752128520312 := by decide +kernel

end RamseyK4Certs.Eval.LowerHK2_R0
