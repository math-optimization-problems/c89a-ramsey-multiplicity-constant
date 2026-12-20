module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard10

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard11
open RamseyK4Certs.Eval.C4Common

def tasks_11_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(22,128,81,145,83,147), (22,132,79,139,89,149), (22,134,81,139,89,147), (22,171,79,166,99,149), (22,173,81,166,99,147), (22,179,89,166,99,139), (22,185,83,166,99,145), (23,114,78,148,80,150), (23,117,82,140,88,146), (23,125,78,146,82,150), (23,127,80,146,82,148), (23,131,78,140,88,150)]
public theorem thm_c4b_11_a : evalC4BlueList40 tasks_11_a 0 = 127636177252852671339305020328739872340408315728869525 := by decide +kernel
def tasks_11_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(23,133,80,140,88,148), (23,170,78,167,98,150), (23,172,80,167,98,148), (23,178,88,167,98,140), (23,184,82,167,98,146), (24,118,75,139,89,158), (24,120,75,137,91,158), (24,122,75,135,93,158), (24,130,91,135,93,137), (24,132,89,135,93,139), (24,134,89,137,91,139)]
public theorem thm_c4b_11_b : evalC4BlueList40 tasks_11_b 0 = 111116198737978393560930506585494930453058405875195627 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard11
