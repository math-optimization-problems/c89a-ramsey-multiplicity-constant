module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.K4Shard00

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_B1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 false 48 48 0 = 59732994780864110827258917654222540201192213 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_B1
