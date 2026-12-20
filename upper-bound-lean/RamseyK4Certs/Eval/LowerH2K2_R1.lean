module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.LowerHK2_B1

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH2K2_R1
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h2k2 : evalH2K2RangeA true 132 60 0 = 156877013057299694659118130533930779761456012 := by decide +kernel

end RamseyK4Certs.Eval.LowerH2K2_R1
