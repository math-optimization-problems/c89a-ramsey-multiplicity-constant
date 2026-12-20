module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard28

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard16
open RamseyK4Certs.Eval.C4Common

def tasks_16_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(85,176,124,183,128,179), (85,190,20,48,26,42), (86,92,19,121,41,172), (86,96,27,188,49,133), (86,102,19,188,41,133), (86,138,125,133,180,188), (86,140,123,133,178,188), (86,148,121,133,172,188), (86,165,121,180,125,172), (86,167,121,178,123,172), (86,177,123,180,125,178)]
public theorem thm_c4r_16_a : evalC4RedList40 tasks_16_a 0 = 321000513203506714583244151208436631740946998582239457 := by decide +kernel
def tasks_16_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(86,191,19,49,27,41), (87,93,18,122,40,173), (87,97,26,189,48,134), (87,103,18,189,40,134), (87,137,126,134,181,189), (87,139,124,134,179,189), (87,147,122,134,173,189), (87,164,122,181,126,173), (87,166,122,179,124,173), (87,176,124,181,126,179), (87,190,18,48,26,40)]
public theorem thm_c4r_16_b : evalC4RedList40 tasks_16_b 0 = 319942976915444336498564502425271000829237900123359710 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard16
