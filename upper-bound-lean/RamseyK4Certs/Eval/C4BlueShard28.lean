module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.DiagShard06

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard28
open RamseyK4Certs.Eval.C4Common

def tasks_28_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(139,164,118,187,132,169), (139,174,132,189,134,187), (139,190,22,46,24,44), (140,142,123,133,178,188), (140,144,123,131,178,186), (140,152,117,123,168,178), (140,163,117,188,133,168), (140,165,117,186,131,168), (140,175,131,188,133,186), (140,191,23,47,25,45), (141,147,122,134,173,189)]
public theorem thm_c4b_28_a : evalC4BlueList40 tasks_28_a 0 = 111157468919515955830009351567017613149553712631116402 := by decide +kernel
def tasks_28_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(141,164,122,181,126,173), (141,166,122,179,124,173), (141,176,124,181,126,179), (141,190,18,48,26,40), (142,148,121,133,172,188), (142,165,121,180,125,172), (142,167,121,178,123,172), (142,177,123,180,125,178), (142,191,19,49,27,41), (143,149,120,132,171,187), (143,162,120,183,128,171)]
public theorem thm_c4b_28_b : evalC4BlueList40 tasks_28_b 0 = 120365166851909419721070899380200484291134914534600831 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard28
