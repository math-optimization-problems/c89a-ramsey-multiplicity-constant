module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard06

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard00
open RamseyK4Certs.Eval.K4Common

def tasks_00_a : List (Nat × Nat × Nat × Nat) := [(0,62,70,73), (0,63,71,73), (0,64,72,73), (0,65,68,73), (0,66,67,73), (0,69,73,104)]
public theorem thm_k4_00_a : evalK4List20 tasks_00_a 0 = 23522690319983333693486932897565460002792515964011607580178082955264 := by decide +kernel
def tasks_00_b : List (Nat × Nat × Nat × Nat) := [(1,19,41,191), (1,21,43,191), (1,23,45,191), (1,25,47,191), (1,27,49,191), (1,29,51,191)]
public theorem thm_k4_00_b : evalK4List20 tasks_00_b 0 = 19128785590195265517942336161267133706467270973440770208240834183168 := by decide +kernel
def tasks_00_c : List (Nat × Nat × Nat × Nat) := [(2,18,40,190), (2,20,42,190), (2,22,44,190), (2,24,46,190), (2,26,48,190), (2,28,50,190)]
public theorem thm_k4_00_c : evalK4List20 tasks_00_c 0 = 19107836560969062978474668078002800324670466726678355946554422984704 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard00
