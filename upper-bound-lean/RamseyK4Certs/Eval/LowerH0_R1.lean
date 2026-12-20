module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.EGShard12

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_R1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK true 18 24 = 357968702491660458021093573465816 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_R1
