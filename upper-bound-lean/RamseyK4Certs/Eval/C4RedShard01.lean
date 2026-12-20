module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard06

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard01
open RamseyK4Certs.Eval.C4Common

def tasks_01_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(1,152,19,43,21,41), (1,159,25,49,27,47), (1,163,19,29,41,51), (1,165,21,29,43,51), (1,167,23,29,45,51), (1,175,27,29,49,51), (1,177,25,29,47,51), (2,135,18,46,24,40), (2,137,20,46,24,42), (2,139,22,46,24,44), (2,141,18,48,26,40), (2,143,20,48,26,42)]
public theorem thm_c4r_01_a : evalC4RedList40 tasks_01_a 0 = 346405457820738524999656765409562599549993888439115230 := by decide +kernel
def tasks_01_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(2,145,22,48,26,44), (2,147,20,44,22,42), (2,149,18,44,22,40), (2,151,18,42,20,40), (2,158,24,48,26,46), (2,162,18,28,40,50), (2,164,20,28,42,50), (2,166,22,28,44,50), (2,174,26,28,48,50), (2,176,24,28,46,50), (3,7,30,68,58,65)]
public theorem thm_c4r_01_b : evalC4RedList40 tasks_01_b 0 = 328778522095549347300086379694989085549741850806439258 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard01
