module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard11

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard27
open RamseyK4Certs.Eval.C4Common

def tasks_27_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(137,158,24,120,46,171), (137,164,20,181,42,126), (137,176,24,181,46,126), (138,140,25,133,47,188), (138,144,21,119,43,170), (138,148,21,133,43,188), (138,152,21,129,43,184), (138,159,25,119,47,170), (138,165,21,180,43,125), (138,177,25,180,47,125), (139,145,22,118,44,169)]
public theorem thm_c4r_27_a : evalC4RedList40 tasks_27_a 0 = 327714313913951526163335190373112645160577213320909179 := by decide +kernel
def tasks_27_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(139,147,22,134,44,189), (139,149,22,132,44,187), (139,158,24,118,46,169), (139,166,22,179,44,124), (139,176,24,179,46,124), (140,146,23,117,45,168), (140,148,23,133,45,188), (140,150,23,131,45,186), (140,159,25,117,47,168), (140,167,23,178,45,123), (140,177,25,178,47,123)]
public theorem thm_c4r_27_b : evalC4RedList40 tasks_27_b 0 = 304947082739871878173181427136282347597093696303517922 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard27
