module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.DiagShard07

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard29
open RamseyK4Certs.Eval.C4Common

def tasks_29_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(143,166,120,179,124,171), (143,176,124,183,128,179), (143,190,20,48,26,42), (144,150,119,131,170,186), (144,163,119,182,127,170), (144,167,119,178,123,170), (144,177,123,182,127,178), (144,191,21,49,27,43), (145,151,118,130,169,185), (145,162,118,183,128,169), (145,164,118,181,126,169)]
public theorem thm_c4b_29_a : evalC4BlueList40 tasks_29_a 0 = 122639744175788036041857966640269133049648993619713270 := by decide +kernel
def tasks_29_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(145,176,126,183,128,181), (145,190,22,48,26,44), (146,152,117,129,168,184), (146,163,117,182,127,168), (146,165,117,180,125,168), (146,177,125,182,127,180), (146,191,23,49,27,45), (147,158,115,122,161,173), (147,162,128,189,134,183), (147,174,115,189,134,161), (147,176,115,183,128,161)]
public theorem thm_c4b_29_b : evalC4BlueList40 tasks_29_b 0 = 118627469588855041712890031592638996736196716025846259 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard29
