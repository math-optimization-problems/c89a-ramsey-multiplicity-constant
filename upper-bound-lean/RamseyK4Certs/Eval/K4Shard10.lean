module

public import RamseyK4Certs.Eval.K4Common

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard10
open RamseyK4Certs.Eval.K4Common

def tasks_10_a : List (Nat × Nat × Nat × Nat) := [(77,115,151,161), (77,118,151,169), (77,124,151,179), (77,130,151,185), (78,114,150,160), (78,119,150,170)]
public theorem thm_k4_10_a : evalK4List20 tasks_10_a 0 = 20411513063879918238566337211317830327859435474455262726200584306688 := by decide +kernel
def tasks_10_b : List (Nat × Nat × Nat × Nat) := [(78,125,150,180), (78,131,150,186), (79,115,149,161), (79,120,149,171), (79,126,149,181), (79,132,149,187)]
public theorem thm_k4_10_b : evalK4List20 tasks_10_b 0 = 18306887091318642756480237419279205120708451888402290758571589107712 := by decide +kernel
def tasks_10_c : List (Nat × Nat × Nat × Nat) := [(80,114,148,160), (80,121,148,172), (80,127,148,182), (80,133,148,188), (81,115,147,161), (81,122,147,173)]
public theorem thm_k4_10_c : evalK4List20 tasks_10_c 0 = 18855233394588469116428636586681195769697110789738011592783535538176 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard10
