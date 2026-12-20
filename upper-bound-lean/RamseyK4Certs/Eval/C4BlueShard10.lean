module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard29

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard10
open RamseyK4Certs.Eval.C4Common

def tasks_10_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(20,115,77,147,81,151), (20,120,85,137,91,143), (20,124,77,143,85,151), (20,128,81,143,85,147), (20,130,77,137,91,151), (20,134,81,137,91,147), (20,169,77,164,101,151), (20,173,81,164,101,147), (20,181,91,164,101,137), (20,187,85,164,101,143), (21,114,76,148,80,152), (21,119,84,138,90,144)]
public theorem thm_c4b_10_a : evalC4BlueList40 tasks_10_a 0 = 134699801205077898742837036684421391593536947903602190 := by decide +kernel
def tasks_10_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(21,123,76,144,84,152), (21,127,80,144,84,148), (21,129,76,138,90,152), (21,133,80,138,90,148), (21,168,76,165,100,152), (21,172,80,165,100,148), (21,180,90,165,100,138), (21,186,84,165,100,144), (22,115,79,147,81,149), (22,118,83,139,89,145), (22,126,79,145,83,149)]
public theorem thm_c4b_10_b : evalC4BlueList40 tasks_10_b 0 = 120622143191146761075651587263273576131566838974914790 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard10
