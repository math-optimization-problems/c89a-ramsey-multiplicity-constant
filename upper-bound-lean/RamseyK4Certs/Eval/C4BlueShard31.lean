module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard11

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard31
open RamseyK4Certs.Eval.C4Common

def tasks_31_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(152,167,123,184,129,178), (152,175,114,184,129,160), (152,177,114,178,123,160), (152,191,19,43,21,41), (158,162,118,171,120,169), (158,164,118,173,122,169), (158,166,120,173,122,171), (158,190,24,48,26,46), (159,163,117,170,119,168), (159,165,117,172,121,168), (159,167,119,172,121,170)]
public theorem thm_c4b_31_a : evalC4BlueList40 tasks_31_a 0 = 118156882486149504607787785631506751619658930631741417 := by decide +kernel
def tasks_31_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(159,191,25,49,27,47), (162,190,18,28,40,50), (163,191,19,29,41,51), (164,190,20,28,42,50), (165,191,21,29,43,51), (166,190,22,28,44,50), (167,191,23,29,45,51), (174,190,26,28,48,50), (175,191,27,29,49,51), (176,190,24,28,46,50), (177,191,25,29,47,51)]
public theorem thm_c4b_31_b : evalC4BlueList40 tasks_31_b 0 = 108186112682017381394840356158829586226307163436151628 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard31
