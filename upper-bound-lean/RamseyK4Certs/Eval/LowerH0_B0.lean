module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.P4Shard01

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_B0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK false 0 18 = 236120378542320316460549229390698 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_B0
