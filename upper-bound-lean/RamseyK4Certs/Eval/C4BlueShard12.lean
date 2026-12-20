module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard22

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard12
open RamseyK4Certs.Eval.C4Common

def tasks_12_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(24,161,75,176,95,158), (24,179,89,176,95,139), (24,181,91,176,95,137), (24,183,93,176,95,135), (25,117,74,140,88,159), (25,119,74,138,90,159), (25,121,74,136,92,159), (25,129,90,136,92,138), (25,131,88,136,92,140), (25,133,88,138,90,140), (25,160,74,177,94,159), (25,178,88,177,94,140)]
public theorem thm_c4b_12_a : evalC4BlueList40 tasks_12_a 0 = 117236892783041870197376161692837319687772760509057488 := by decide +kernel
def tasks_12_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(25,180,90,177,94,138), (25,182,92,177,94,136), (26,118,75,145,83,158), (26,120,75,143,85,158), (26,122,75,141,87,158), (26,124,85,141,87,143), (26,126,83,141,87,145), (26,128,83,143,85,145), (26,161,75,174,97,158), (26,185,83,174,97,145), (26,187,85,174,97,143)]
public theorem thm_c4b_12_b : evalC4BlueList40 tasks_12_b 0 = 111895571062477967232705550856231007213988785287222527 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard12
