module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.K4Shard01

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_B2
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 false 48 96 0 = 59743584130099493045348674199432300469930936 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_B2
