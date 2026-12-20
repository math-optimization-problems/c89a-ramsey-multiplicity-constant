module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.P4Shard11

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_B3
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK false 76 116 = 139625023882703952853716059015372 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_B3
