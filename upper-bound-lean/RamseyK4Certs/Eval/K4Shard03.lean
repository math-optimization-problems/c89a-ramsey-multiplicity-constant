module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard13

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard03
open RamseyK4Certs.Eval.K4Common

def tasks_03_a : List (Nat × Nat × Nat × Nat) := [(9,33,54,155), (9,36,57,155), (9,37,60,155), (9,38,59,155), (9,64,72,155), (9,69,104,155)]
public theorem thm_k4_03_a : evalK4List20 tasks_03_a 0 = 23346349464169073411403378019872015148710767092982614870966071713792 := by decide +kernel
def tasks_03_b : List (Nat × Nat × Nat × Nat) := [(10,31,52,154), (10,34,55,154), (10,38,59,154), (10,39,61,154), (10,62,70,154), (10,69,104,154)]
public theorem thm_k4_03_b : evalK4List20 tasks_03_b 0 = 23413407423152340088512549945538863277025738873610060125343613714432 := by decide +kernel
def tasks_03_c : List (Nat × Nat × Nat × Nat) := [(11,32,53,153), (11,35,56,153), (11,37,60,153), (11,39,61,153), (11,63,71,153), (11,69,104,153)]
public theorem thm_k4_03_c : evalK4List20 tasks_03_c 0 = 22921929205593729509990326008593750042485835648699616887213868046976 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard03
