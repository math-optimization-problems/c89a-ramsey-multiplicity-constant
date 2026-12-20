module

public import RamseyK4Certs.Eval.LowerMacro
import RamseyK4Certs.Eval.EGShard10

@[expose] public section

namespace RamseyK4Certs.Eval.LowerH0_R0
open RamseyK4Certs.Eval.LowerMacro

public theorem thm_h0 : evalH0RangeK true 0 18 = 397023981406262632255489239955656 := by decide +kernel

end RamseyK4Certs.Eval.LowerH0_R0
