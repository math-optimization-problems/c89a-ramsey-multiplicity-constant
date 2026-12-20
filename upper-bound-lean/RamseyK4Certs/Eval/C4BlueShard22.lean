module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard30

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard22
open RamseyK4Certs.Eval.C4Common

def tasks_22_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(80,96,114,188,133,160), (80,102,127,188,133,182), (81,87,122,134,173,189), (81,93,122,128,173,183), (81,95,115,183,128,161), (81,97,115,189,134,161), (81,103,128,189,134,183), (82,90,125,129,180,184), (82,92,127,129,182,184), (82,94,125,182,127,180), (82,100,117,180,125,168)]
public theorem thm_c4b_22_a : evalC4BlueList40 tasks_22_a 0 = 117509665157069620828689445439884401467114665660190383 := by decide +kernel
def tasks_22_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(82,102,117,182,127,168), (83,91,126,130,181,185), (83,93,128,130,183,185), (83,95,126,183,128,181), (83,101,118,181,126,169), (83,103,118,183,128,169), (84,88,123,131,178,186), (84,92,127,131,182,186), (84,94,123,182,127,178), (84,98,119,178,123,170), (84,102,119,182,127,170)]
public theorem thm_c4b_22_b : evalC4BlueList40 tasks_22_b 0 = 117405467099509185894448097803309797559707938918613234 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard22
