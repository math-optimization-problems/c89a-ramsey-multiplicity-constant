module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.P4Common

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard13
open RamseyK4Certs.Eval.K4Common

def tasks_13_a : List (Nat × Nat × Nat × Nat) := [(90,129,138,184), (90,133,138,188), (91,120,137,171), (91,126,137,181), (91,130,137,185), (91,134,137,189)]
public theorem thm_k4_13_a : evalK4List20 tasks_13_a 0 = 18995841847432701614208631697031354195330674918576831380479507693568 := by decide +kernel
def tasks_13_b : List (Nat × Nat × Nat × Nat) := [(92,121,136,172), (92,127,136,182), (92,129,136,184), (92,131,136,186), (93,122,135,173), (93,128,135,183)]
public theorem thm_k4_13_b : evalK4List20 tasks_13_b 0 = 19602203954490293758217662462903209206417878631700995073293997309952 := by decide +kernel
def tasks_13_c : List (Nat × Nat × Nat × Nat) := [(93,130,135,185), (93,132,135,187), (94,114,160,177), (94,123,177,178), (94,125,177,180), (94,127,177,182)]
public theorem thm_k4_13_c : evalK4List20 tasks_13_c 0 = 19307673369981554548447001205871859692702379266156785055995285995520 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard13
