module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard23

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard14
open RamseyK4Certs.Eval.C4Common

def tasks_14_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(81,176,115,183,128,161), (81,190,20,44,22,42), (82,84,27,127,49,182), (82,86,27,125,49,180), (82,88,23,117,45,168), (82,96,27,184,49,129), (82,98,23,184,45,129), (82,136,127,129,182,184), (82,138,125,129,180,184), (82,152,117,129,168,184), (82,163,117,182,127,168), (82,165,117,180,125,168)]
public theorem thm_c4r_14_a : evalC4RedList40 tasks_14_a 0 = 349097075208015439747329759491436852133296772037745425 := by decide +kernel
def tasks_14_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(82,177,125,182,127,180), (82,191,23,49,27,45), (83,85,26,128,48,183), (83,87,26,126,48,181), (83,89,22,118,44,169), (83,97,26,185,48,130), (83,99,22,185,44,130), (83,135,128,130,183,185), (83,137,126,130,181,185), (83,151,118,130,169,185), (83,162,118,183,128,169)]
public theorem thm_c4r_14_b : evalC4RedList40 tasks_14_b 0 = 320512602776727755949678245902752431642136976893609714 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard14
