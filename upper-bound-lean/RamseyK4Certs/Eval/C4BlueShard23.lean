module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard13

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard23
open RamseyK4Certs.Eval.C4Common

def tasks_23_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(85,89,124,132,179,187), (85,93,128,132,183,187), (85,95,124,183,128,179), (85,99,120,179,124,171), (85,103,120,183,128,171), (86,88,123,133,178,188), (86,90,125,133,180,188), (86,94,123,180,125,178), (86,98,121,178,123,172), (86,100,121,180,125,172), (87,89,124,134,179,189)]
public theorem thm_c4b_23_a : evalC4BlueList40 tasks_23_a 0 = 113177693451904509079801096584531202450613053395444819 := by decide +kernel
def tasks_23_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(87,91,126,134,181,189), (87,95,124,181,126,179), (87,99,122,179,124,173), (87,101,122,181,126,173), (88,96,131,188,133,186), (88,100,117,186,131,168), (88,102,117,188,133,168), (89,97,132,189,134,187), (89,101,118,187,132,169), (89,103,118,189,134,169), (90,96,129,188,133,184)]
public theorem thm_c4b_23_b : evalC4BlueList40 tasks_23_b 0 = 111995020332462471834232238706373655390544924997425291 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard23
