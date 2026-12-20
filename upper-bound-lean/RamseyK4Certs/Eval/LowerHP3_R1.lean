module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHP3_B1

@[expose] public section

namespace RamseyK4Certs.Eval.LowerHP3_R1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_hp3 : evalHP3RangeA1 true 48 48 0 = 98988917778259543154067929839242614302645182 := by decide +kernel

end RamseyK4Certs.Eval.LowerHP3_R1
