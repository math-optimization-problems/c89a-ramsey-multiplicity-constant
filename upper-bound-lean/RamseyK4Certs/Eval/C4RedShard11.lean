module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard13

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard11
open RamseyK4Certs.Eval.C4Common

def tasks_11_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(76,177,114,178,123,160), (76,191,19,43,21,41), (77,79,18,115,40,161), (77,81,20,115,42,161), (77,85,20,124,42,179), (77,87,18,124,40,179), (77,91,20,130,42,185), (77,93,18,130,40,185), (77,101,20,169,42,118), (77,103,18,169,40,118), (77,139,118,124,169,179), (77,145,118,130,169,185)]
public theorem thm_c4r_11_a : evalC4RedList40 tasks_11_a 0 = 349116120445872649466131106705907080230087060110223060 := by decide +kernel
def tasks_11_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(77,158,115,118,161,169), (77,166,124,185,130,179), (77,174,115,185,130,161), (77,176,115,179,124,161), (77,190,18,42,20,40), (78,80,23,114,45,160), (78,82,23,125,45,180), (78,86,19,125,41,180), (78,88,23,131,45,186), (78,92,19,131,41,186), (78,98,23,170,45,119)]
public theorem thm_c4r_11_b : evalC4RedList40 tasks_11_b 0 = 305311667881683003483267390792025918121946525648745051 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard11
