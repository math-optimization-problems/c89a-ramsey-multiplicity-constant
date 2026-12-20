module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHP3_B2

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_R2
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 true 48 96 0 = 99001194144059372263464927912207345626412542 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_R2
