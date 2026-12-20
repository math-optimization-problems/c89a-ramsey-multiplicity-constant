module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard00

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard10
open RamseyK4Certs.Eval.C4Common

def tasks_10_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(75,93,24,122,46,173), (75,95,24,161,46,115), (75,97,26,161,48,115), (75,147,115,122,161,173), (75,149,115,120,161,171), (75,151,115,118,161,169), (75,162,118,171,120,169), (75,164,118,173,122,169), (75,166,120,173,122,171), (75,190,24,48,26,46), (76,78,19,114,41,160), (76,80,21,114,43,160)]
public theorem thm_c4r_10_a : evalC4RedList40 tasks_10_a 0 = 351647368097985030631954353630854594190202918540203245 := by decide +kernel
def tasks_10_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(76,84,21,123,43,178), (76,86,19,123,41,178), (76,90,21,129,43,184), (76,92,19,129,41,184), (76,100,21,168,43,117), (76,102,19,168,41,117), (76,140,117,123,168,178), (76,146,117,129,168,184), (76,159,114,117,160,168), (76,167,123,184,129,178), (76,175,114,184,129,160)]
public theorem thm_c4r_10_b : evalC4RedList40 tasks_10_b 0 = 318549846508434721524970823845378472746734986086573331 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard10
