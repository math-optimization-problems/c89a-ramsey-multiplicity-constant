module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHK2_B0

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH2K2_B1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h2k2 : evalH2K2RangeA false 132 60 0 = 119273310100655782329685503667669761035085840 := by decide +kernel

end RamseyK4Certs.Eval.LowerH2K2_B1
