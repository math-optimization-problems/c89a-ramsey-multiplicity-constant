module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard10

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard04
open RamseyK4Certs.Eval.K4Common

def tasks_04_a : List (Nat × Nat × Nat × Nat) := [(12,33,54,113), (12,34,55,113), (12,35,56,113), (12,39,61,113), (12,64,72,113), (12,66,67,113)]
public theorem thm_k4_04_a : evalK4List20 tasks_04_a 0 = 23569356296635001563048584297504971470468025527436301667309973405696 := by decide +kernel
def tasks_04_b : List (Nat × Nat × Nat × Nat) := [(13,31,52,112), (13,35,56,112), (13,36,57,112), (13,37,60,112), (13,62,70,112), (13,66,67,112)]
public theorem thm_k4_04_b : evalK4List20 tasks_04_b 0 = 23320327245376807062441105178913000422348501059249475798505346826240 := by decide +kernel
def tasks_04_c : List (Nat × Nat × Nat × Nat) := [(14,32,53,111), (14,34,55,111), (14,36,57,111), (14,38,59,111), (14,63,71,111), (14,66,67,111)]
public theorem thm_k4_04_c : evalK4List20 tasks_04_c 0 = 23006702324005854516258353737225718750347002229621922127568302490560 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard04
