module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard07

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard01
open RamseyK4Certs.Eval.K4Common

def tasks_01_a : List (Nat × Nat × Nat × Nat) := [(3,30,58,116), (3,37,60,116), (3,38,59,116), (3,39,61,116), (3,65,68,116), (3,66,67,116)]
public theorem thm_k4_01_a : evalK4List20 tasks_01_a 0 = 23069865810397724715370999650288887668531055528654279217385595469824 := by decide +kernel
def tasks_01_b : List (Nat × Nat × Nat × Nat) := [(4,30,58,107), (4,33,54,107), (4,36,57,107), (4,39,61,107), (4,62,70,107), (4,63,71,107)]
public theorem thm_k4_01_b : evalK4List20 tasks_01_b 0 = 23091428784314722718692704981506451878743152639652082954969985352192 := by decide +kernel
def tasks_01_c : List (Nat × Nat × Nat × Nat) := [(5,30,58,105), (5,31,52,105), (5,34,55,105), (5,37,60,105), (5,63,71,105), (5,64,72,105)]
public theorem thm_k4_01_c : evalK4List20 tasks_01_c 0 = 22733431176116993377572483990335702549149509643630717153081041092608 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard01
