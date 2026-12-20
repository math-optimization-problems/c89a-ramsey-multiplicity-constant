module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard09

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard26
open RamseyK4Certs.Eval.C4Common

def tasks_26_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(111,154,34,59,38,55), (111,155,36,59,38,57), (111,156,34,57,36,55), (112,153,35,60,37,56), (112,155,36,60,37,57), (112,156,35,57,36,56), (113,153,35,61,39,56), (113,154,34,61,39,55), (113,156,34,56,35,55), (116,153,37,61,39,60), (116,154,38,61,39,59)]
public theorem thm_c4b_26_a : evalC4BlueList40 tasks_26_a 0 = 128741280014548727615160488345231042639596927930185308 := by decide +kernel
def tasks_26_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(116,155,37,59,38,60), (135,143,128,132,183,187), (135,145,128,130,183,185), (135,147,122,128,173,183), (135,164,122,187,132,173), (135,166,122,185,130,173), (135,174,130,187,132,185), (135,190,18,46,24,40), (136,144,127,131,182,186), (136,146,127,129,182,184), (136,148,121,127,172,182)]
public theorem thm_c4b_26_b : evalC4BlueList40 tasks_26_b 0 = 108293084948572857009549592863428193453566998378426996 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard26
