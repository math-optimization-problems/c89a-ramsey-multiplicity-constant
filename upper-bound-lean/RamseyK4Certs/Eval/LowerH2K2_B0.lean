module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHK2_R0

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH2K2_B0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h2k2 : evalH2K2RangeA false 60 0 0 = 119679990917388278716637746979744353318003592 := by decide +kernel

end RamseyK4Certs.Eval.LowerH2K2_B0
