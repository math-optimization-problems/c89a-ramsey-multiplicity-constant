module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHK2_R1

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH2K2_R0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h2k2 : evalH2K2RangeA true 60 0 0 = 158045223140178685309718108912665545902988084 := by decide +kernel

end RamseyK4Certs.Eval.LowerH2K2_R0
