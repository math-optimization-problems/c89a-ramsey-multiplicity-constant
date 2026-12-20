module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard05

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard02
open RamseyK4Certs.Eval.K4Common

def tasks_02_a : List (Nat × Nat × Nat × Nat) := [(6,30,58,106), (6,32,53,106), (6,35,56,106), (6,38,59,106), (6,62,70,106), (6,64,72,106)]
public theorem thm_k4_02_a : evalK4List20 tasks_02_a 0 = 23433077353616947668369210584845308084487103422774639216095677793120 := by decide +kernel
def tasks_02_b : List (Nat × Nat × Nat × Nat) := [(7,30,58,156), (7,34,55,156), (7,35,56,156), (7,36,57,156), (7,65,68,156), (7,69,104,156)]
public theorem thm_k4_02_b : evalK4List20 tasks_02_b 0 = 23362348528817685168901559948232886229662691298460906630219022046944 := by decide +kernel
def tasks_02_c : List (Nat × Nat × Nat × Nat) := [(8,30,58,157), (8,31,52,157), (8,32,53,157), (8,33,54,157), (8,66,67,157), (8,69,104,157)]
public theorem thm_k4_02_c : evalK4List20 tasks_02_c 0 = 23143964032550863164893921363916145057135387733886125695701686964340 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard02
