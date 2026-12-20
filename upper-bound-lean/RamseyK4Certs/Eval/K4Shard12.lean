module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.C4Common

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard12
open RamseyK4Certs.Eval.K4Common

def tasks_12_a : List (Nat × Nat × Nat × Nat) := [(86,121,142,172), (86,123,142,178), (86,125,142,180), (86,133,142,188), (87,122,141,173), (87,124,141,179)]
public theorem thm_k4_12_a : evalK4List20 tasks_12_a 0 = 19485439599561824322101772898063687259194531461041268172418780411712 := by decide +kernel
def tasks_12_b : List (Nat × Nat × Nat × Nat) := [(87,126,141,181), (87,134,141,189), (88,117,140,168), (88,123,140,178), (88,131,140,186), (88,133,140,188)]
public theorem thm_k4_12_b : evalK4List20 tasks_12_b 0 = 20300009429166097392038967824875324647348580513316263392952144887808 := by decide +kernel
def tasks_12_c : List (Nat × Nat × Nat × Nat) := [(89,118,139,169), (89,124,139,179), (89,132,139,187), (89,134,139,189), (90,119,138,170), (90,125,138,180)]
public theorem thm_k4_12_c : evalK4List20 tasks_12_c 0 = 20041685659811333851578271895936973431395903122386320199058813091840 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard12
