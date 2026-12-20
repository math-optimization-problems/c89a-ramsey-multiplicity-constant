module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHP3_B0

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_R0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 true 48 0 0 = 98982209193208648955368038241399681413905794 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_R0
