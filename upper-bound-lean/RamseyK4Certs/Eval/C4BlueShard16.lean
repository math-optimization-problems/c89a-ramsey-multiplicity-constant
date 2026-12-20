module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard12

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard16
open RamseyK4Certs.Eval.C4Common

def tasks_16_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(43,184,76,138,90,152), (43,188,80,138,90,148), (44,120,79,166,99,149), (44,122,81,166,99,147), (44,124,89,166,99,139), (44,130,83,166,99,145), (44,161,79,147,81,149), (44,169,83,139,89,145), (44,181,79,145,83,149), (44,183,81,145,83,147), (44,187,79,139,89,149)]
public theorem thm_c4b_16_a : evalC4BlueList40 tasks_16_a 0 = 118704231382398979328198387222258149915824158712023733 := by decide +kernel
def tasks_16_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(44,189,81,139,89,147), (45,119,78,167,98,150), (45,121,80,167,98,148), (45,123,88,167,98,140), (45,129,82,167,98,146), (45,160,78,148,80,150), (45,168,82,140,88,146), (45,180,78,146,82,150), (45,182,80,146,82,148), (45,186,78,140,88,150), (45,188,80,140,88,148)]
public theorem thm_c4b_16_b : evalC4BlueList40 tasks_16_b 0 = 114964236503876024498498607953320415126594825682128227 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard16
