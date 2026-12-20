module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard20

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard29
open RamseyK4Certs.Eval.C4Common

def tasks_29_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(144,152,21,123,43,178), (144,159,27,119,49,170), (144,165,21,186,43,131), (144,175,27,186,49,131), (145,147,22,128,44,183), (145,149,22,126,44,181), (145,158,26,118,48,169), (145,166,22,185,44,130), (145,174,26,185,48,130), (146,148,23,127,45,182), (146,150,23,125,45,180)]
public theorem thm_c4r_29_a : evalC4RedList40 tasks_29_a 0 = 325723035849016616097399405099814161201098190731498519 := by decide +kernel
def tasks_29_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(146,159,27,117,49,168), (146,167,23,184,45,129), (146,175,27,184,49,129), (147,149,22,115,44,161), (147,151,20,115,42,161), (147,164,20,173,42,122), (147,166,22,173,44,122), (148,150,23,114,45,160), (148,152,21,114,43,160), (148,165,21,172,43,121), (148,167,23,172,45,121)]
public theorem thm_c4r_29_b : evalC4RedList40 tasks_29_b 0 = 333846947713318134855765462724567036818859035478362916 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard29
