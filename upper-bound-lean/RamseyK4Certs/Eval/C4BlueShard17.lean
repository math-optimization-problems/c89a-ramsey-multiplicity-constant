module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard21

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard17
open RamseyK4Certs.Eval.C4Common

def tasks_17_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(46,115,75,176,95,158), (46,124,89,176,95,139), (46,126,91,176,95,137), (46,128,93,176,95,135), (46,169,75,139,89,158), (46,171,75,137,91,158), (46,173,75,135,93,158), (46,185,91,135,93,137), (46,187,89,135,93,139), (46,189,89,137,91,139), (47,114,74,177,94,159)]
public theorem thm_c4b_17_a : evalC4BlueList40 tasks_17_a 0 = 107588586715333707255207161265536570084847969895748147 := by decide +kernel
def tasks_17_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(47,123,88,177,94,140), (47,125,90,177,94,138), (47,127,92,177,94,136), (47,168,74,140,88,159), (47,170,74,138,90,159), (47,172,74,136,92,159), (47,184,90,136,92,138), (47,186,88,136,92,140), (47,188,88,138,90,140), (48,115,75,174,97,158), (48,130,83,174,97,145)]
public theorem thm_c4b_17_b : evalC4BlueList40 tasks_17_b 0 = 109316970157825305237542929376139570989134487615276587 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard17
