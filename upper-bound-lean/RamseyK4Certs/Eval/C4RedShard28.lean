module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard19

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard28
open RamseyK4Certs.Eval.C4Common

def tasks_28_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(141,143,26,124,48,179), (141,145,26,126,48,181), (141,149,18,126,40,181), (141,151,18,124,40,179), (141,158,26,122,48,173), (141,162,18,189,40,134), (141,174,26,189,48,134), (142,144,27,123,49,178), (142,146,27,125,49,180), (142,150,19,125,41,180), (142,152,19,123,41,178)]
public theorem thm_c4r_28_a : evalC4RedList40 tasks_28_a 0 = 313126167745708188961810771472724095133741468504982874 := by decide +kernel
def tasks_28_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(142,159,27,121,49,172), (142,163,19,188,41,133), (142,175,27,188,49,133), (143,145,26,128,48,183), (143,147,20,128,42,183), (143,151,20,124,42,179), (143,158,26,120,48,171), (143,164,20,187,42,132), (143,174,26,187,48,132), (144,146,27,127,49,182), (144,148,21,127,43,182)]
public theorem thm_c4r_28_b : evalC4RedList40 tasks_28_b 0 = 324902250720708953810252421460429678223054730282633433 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard28
