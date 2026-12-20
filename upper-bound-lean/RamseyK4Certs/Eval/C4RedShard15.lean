module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard01

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard15
open RamseyK4Certs.Eval.C4Common

def tasks_15_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(83,164,118,181,126,169), (83,176,126,183,128,181), (83,190,22,48,26,44), (84,86,27,123,49,178), (84,90,21,119,43,170), (84,96,27,186,49,131), (84,100,21,186,43,131), (84,136,127,131,182,186), (84,140,123,131,178,186), (84,150,119,131,170,186), (84,163,119,182,127,170), (84,167,119,178,123,170)]
public theorem thm_c4r_15_a : evalC4RedList40 tasks_15_a 0 = 349508479003082350306019266167781736294172326858486925 := by decide +kernel
def tasks_15_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(84,177,123,182,127,178), (84,191,21,49,27,43), (85,87,26,124,48,179), (85,91,20,120,42,171), (85,97,26,187,48,132), (85,101,20,187,42,132), (85,135,128,132,183,187), (85,139,124,132,179,187), (85,149,120,132,171,187), (85,162,120,183,128,171), (85,166,120,179,124,171)]
public theorem thm_c4r_15_b : evalC4RedList40 tasks_15_b 0 = 322300205153629557900545353606162736711309926552325944 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard15
