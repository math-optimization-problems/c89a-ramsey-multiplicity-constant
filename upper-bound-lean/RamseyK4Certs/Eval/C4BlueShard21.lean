module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard23

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard21
open RamseyK4Certs.Eval.C4Common

def tasks_21_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(76,88,117,123,168,178), (76,94,114,178,123,160), (76,96,114,184,129,160), (76,98,123,184,129,178), (77,83,118,130,169,185), (77,89,118,124,169,179), (77,95,115,179,124,161), (77,97,115,185,130,161), (77,99,124,185,130,179), (78,84,119,131,170,186), (78,90,119,125,170,180)]
public theorem thm_c4b_21_a : evalC4BlueList40 tasks_21_a 0 = 122789601574504303748036912128693202921928027154196410 := by decide +kernel
def tasks_21_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(78,94,114,180,125,160), (78,96,114,186,131,160), (78,100,125,186,131,180), (79,85,120,132,171,187), (79,91,120,126,171,181), (79,95,115,181,126,161), (79,97,115,187,132,161), (79,101,126,187,132,181), (80,86,121,133,172,188), (80,92,121,127,172,182), (80,94,114,182,127,160)]
public theorem thm_c4b_21_b : evalC4BlueList40 tasks_21_b 0 = 117519809168664836860247666891686250558683347270935677 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard21
