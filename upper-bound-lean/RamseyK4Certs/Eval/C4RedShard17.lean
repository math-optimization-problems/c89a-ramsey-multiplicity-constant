module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard29

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard17
open RamseyK4Certs.Eval.C4Common

def tasks_17_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(88,90,25,133,47,188), (88,92,25,131,47,186), (88,94,25,178,47,123), (88,98,23,178,45,123), (88,142,123,133,178,188), (88,144,123,131,178,186), (88,152,117,123,168,178), (88,163,117,188,133,168), (88,165,117,186,131,168), (88,175,131,188,133,186), (88,191,23,47,25,45)]
public theorem thm_c4r_17_a : evalC4RedList40 tasks_17_a 0 = 325764521316131092301888471248176786411234857865448734 := by decide +kernel
def tasks_17_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(89,91,24,134,46,189), (89,93,24,132,46,187), (89,95,24,179,46,124), (89,99,22,179,44,124), (89,141,124,134,179,189), (89,143,124,132,179,187), (89,151,118,124,169,179), (89,162,118,189,134,169), (89,164,118,187,132,169), (89,174,132,189,134,187), (89,190,22,46,24,44)]
public theorem thm_c4r_17_b : evalC4RedList40 tasks_17_b 0 = 325200360481744783228117963278248474482247656991775706 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard17
