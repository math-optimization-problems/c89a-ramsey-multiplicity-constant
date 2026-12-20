module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHP3_B3

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_R3
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 true 48 144 0 = 99013424980918523270439361036896823791828508 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_R3
