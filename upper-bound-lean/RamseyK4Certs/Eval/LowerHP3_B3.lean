module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.K4Shard15

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_B3
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 false 48 144 0 = 59748307563328303152494744945760750222592672 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_B3
