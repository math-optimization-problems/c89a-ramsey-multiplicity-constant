module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard31

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard19
open RamseyK4Certs.Eval.C4Common

def tasks_19_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(50,179,95,166,99,176), (50,181,95,164,101,176), (50,183,95,162,103,176), (50,185,97,166,99,174), (50,187,97,164,101,174), (50,189,97,162,103,174), (51,160,94,175,96,177), (51,168,100,163,102,165), (51,170,98,163,102,167), (51,172,98,165,100,167), (51,178,94,167,98,177)]
public theorem thm_c4b_19_a : evalC4BlueList40 tasks_19_a 0 = 119807094183930888221268166387104818422290267179603062 := by decide +kernel
def tasks_19_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(51,180,94,165,100,177), (51,182,94,163,102,177), (51,184,96,167,98,175), (51,186,96,165,100,175), (51,188,96,163,102,175), (73,105,63,72,64,71), (73,106,62,72,64,70), (73,107,62,71,63,70), (73,108,63,68,65,71), (73,109,62,68,65,70), (73,110,64,68,65,72)]
public theorem thm_c4b_19_b : evalC4BlueList40 tasks_19_b 0 = 119102961710325276063082538225645676767815684495346413 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard19
