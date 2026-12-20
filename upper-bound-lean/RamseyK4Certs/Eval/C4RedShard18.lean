module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard31

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard18
open RamseyK4Certs.Eval.C4Common

def tasks_18_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(90,92,25,129,47,184), (90,94,25,180,47,125), (90,100,21,180,43,125), (90,142,125,133,180,188), (90,146,125,129,180,184), (90,150,119,125,170,180), (90,163,119,188,133,170), (90,167,119,184,129,170), (90,175,129,188,133,184), (90,191,21,47,25,43), (91,93,24,130,46,185)]
public theorem thm_c4r_18_a : evalC4RedList40 tasks_18_a 0 = 323676096006754580526153524742712133897779375776440185 := by decide +kernel
def tasks_18_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(91,95,24,181,46,126), (91,101,20,181,42,126), (91,141,126,134,181,189), (91,145,126,130,181,185), (91,149,120,126,171,181), (91,162,120,189,134,171), (91,166,120,185,130,171), (91,174,130,189,134,185), (91,190,20,46,24,42), (92,94,25,182,47,127), (92,102,19,182,41,127)]
public theorem thm_c4r_18_b : evalC4RedList40 tasks_18_b 0 = 322811859427211070915913041003937308168242810762479747 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard18
