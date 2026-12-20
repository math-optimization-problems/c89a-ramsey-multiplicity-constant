module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard22

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard20
open RamseyK4Certs.Eval.C4Common

def tasks_20_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(94,146,125,182,127,180), (94,148,114,182,127,160), (94,150,114,180,125,160), (94,152,114,178,123,160), (94,191,25,29,47,51), (95,97,28,115,50,161), (95,99,28,124,50,179), (95,101,28,126,50,181), (95,103,28,128,50,183), (95,141,124,181,126,179), (95,143,124,183,128,179)]
public theorem thm_c4r_20_a : evalC4RedList40 tasks_20_a 0 = 308591564069841828884166854789980852528160736635818853 := by decide +kernel
def tasks_20_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(95,145,126,183,128,181), (95,147,115,183,128,161), (95,149,115,181,126,161), (95,151,115,179,124,161), (95,190,24,28,46,50), (96,98,29,129,51,184), (96,100,29,131,51,186), (96,102,29,133,51,188), (96,136,129,186,131,184), (96,138,129,188,133,184), (96,140,131,188,133,186)]
public theorem thm_c4r_20_b : evalC4RedList40 tasks_20_b 0 = 314777859511844647083590707584107761117405277883252681 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard20
