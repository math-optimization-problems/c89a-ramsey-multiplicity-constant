module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard12

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard21
open RamseyK4Certs.Eval.C4Common

def tasks_21_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(96,148,114,188,133,160), (96,150,114,186,131,160), (96,152,114,184,129,160), (96,191,27,29,49,51), (97,99,28,130,50,185), (97,101,28,132,50,187), (97,103,28,134,50,189), (97,135,130,187,132,185), (97,137,130,189,134,185), (97,139,132,189,134,187), (97,147,115,189,134,161)]
public theorem thm_c4r_21_a : evalC4RedList40 tasks_21_a 0 = 307745716455832469914708425513849937963466404857490900 := by decide +kernel
def tasks_21_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(97,149,115,187,132,161), (97,151,115,185,130,161), (97,190,26,28,48,50), (98,100,29,121,51,172), (98,102,29,119,51,170), (98,136,121,184,129,172), (98,138,119,184,129,170), (98,142,121,178,123,172), (98,144,119,178,123,170), (98,152,123,184,129,178), (98,159,119,172,121,170)]
public theorem thm_c4r_21_b : evalC4RedList40 tasks_21_b 0 = 305653763556710098570034327233668043108057554776841869 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard21
