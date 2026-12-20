module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard09

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard30
open RamseyK4Certs.Eval.C4Common

def tasks_30_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(149,151,18,115,40,161), (149,162,18,171,40,120), (149,166,22,171,44,120), (150,152,19,114,41,160), (150,163,19,170,41,119), (150,167,23,170,45,119), (151,162,18,169,40,118), (151,164,20,169,42,118), (152,163,19,168,41,117), (152,165,21,168,43,117), (153,154,39,69,61,104)]
public theorem thm_c4r_30_a : evalC4RedList40 tasks_30_a 0 = 348911619528118843600848239413205459479065754729592264 := by decide +kernel
def tasks_30_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(153,155,37,69,60,104), (153,156,35,69,56,104), (153,157,32,69,53,104), (154,155,38,69,59,104), (154,156,34,69,55,104), (154,157,31,69,52,104), (155,156,36,69,57,104), (155,157,33,69,54,104), (156,157,30,69,58,104), (158,174,26,161,48,115), (158,176,24,161,46,115)]
public theorem thm_c4r_30_b : evalC4RedList40 tasks_30_b 0 = 381499425248216858585997409893428870969144167191509699 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard30
