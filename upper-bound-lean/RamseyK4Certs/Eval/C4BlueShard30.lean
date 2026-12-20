module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.DiagShard00

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard30
open RamseyK4Certs.Eval.C4Common

def tasks_30_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(147,190,20,44,22,42), (148,159,114,121,160,172), (148,163,127,188,133,182), (148,175,114,188,133,160), (148,177,114,182,127,160), (148,191,21,45,23,43), (149,158,115,120,161,171), (149,164,126,187,132,181), (149,174,115,187,132,161), (149,176,115,181,126,161), (149,190,18,44,22,40)]
public theorem thm_c4b_30_a : evalC4BlueList40 tasks_30_a 0 = 117498955865478128833698739862753630034482742738408529 := by decide +kernel
def tasks_30_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(150,159,114,119,160,170), (150,165,125,186,131,180), (150,175,114,186,131,160), (150,177,114,180,125,160), (150,191,19,45,23,41), (151,158,115,118,161,169), (151,166,124,185,130,179), (151,174,115,185,130,161), (151,176,115,179,124,161), (151,190,18,42,20,40), (152,159,114,117,160,168)]
public theorem thm_c4b_30_b : evalC4BlueList40 tasks_30_b 0 = 117608526481594113160296683628008007452491663599668701 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard30
