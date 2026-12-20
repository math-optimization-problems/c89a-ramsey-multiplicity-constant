module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.DiagShard05

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard27
open RamseyK4Certs.Eval.C4Common

def tasks_27_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(136,165,121,186,131,172), (136,167,121,184,129,172), (136,175,129,186,131,184), (136,191,19,47,25,41), (137,141,126,134,181,189), (137,145,126,130,181,185), (137,149,120,126,171,181), (137,162,120,189,134,171), (137,166,120,185,130,171), (137,174,130,189,134,185), (137,190,20,46,24,42)]
public theorem thm_c4b_27_a : evalC4BlueList40 tasks_27_a 0 = 116266347377947710304466615942037114585369231466552829 := by decide +kernel
def tasks_27_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(138,142,125,133,180,188), (138,146,125,129,180,184), (138,150,119,125,170,180), (138,163,119,188,133,170), (138,167,119,184,129,170), (138,175,129,188,133,184), (138,191,21,47,25,43), (139,141,124,134,179,189), (139,143,124,132,179,187), (139,151,118,124,169,179), (139,162,118,189,134,169)]
public theorem thm_c4b_27_b : evalC4BlueList40 tasks_27_b 0 = 111462150090064859826606417276275087019795196975176347 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard27
