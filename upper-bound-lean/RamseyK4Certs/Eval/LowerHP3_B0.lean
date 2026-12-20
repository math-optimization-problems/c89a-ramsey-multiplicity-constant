module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.K4Shard02

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_B0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 false 48 0 0 = 59728651668094957544271433200794346023139173 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_B0
