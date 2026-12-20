module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard08

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard05
open RamseyK4Certs.Eval.C4Common

def tasks_05_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(7,113,34,56,35,55), (8,9,33,69,54,104), (8,10,31,69,52,104), (8,11,32,69,53,104), (8,12,33,67,54,66), (8,13,31,67,52,66), (8,14,32,67,53,66), (8,73,66,69,67,104), (8,105,30,52,31,58), (8,106,30,53,32,58), (8,107,30,54,33,58), (8,108,31,54,33,52)]
public theorem thm_c4r_05_a : evalC4RedList40 tasks_05_a 0 = 435428491865411853151895412332227400735036430833317352 := by decide +kernel
def tasks_05_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(8,109,32,54,33,53), (8,110,31,53,32,52), (9,10,38,69,59,104), (9,11,37,69,60,104), (9,12,33,72,54,64), (9,15,36,72,57,64), (9,73,64,69,72,104), (9,107,33,57,36,54), (9,108,33,59,38,54), (9,109,33,60,37,54), (9,111,36,59,38,57)]
public theorem thm_c4r_05_b : evalC4RedList40 tasks_05_b 0 = 399411284255117922127050085686846664728432683441054437 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard05
