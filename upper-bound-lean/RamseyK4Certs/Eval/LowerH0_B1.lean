module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.P4Shard00

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_B1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK false 18 24 = 230489361054844099749100693080773 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_B1
