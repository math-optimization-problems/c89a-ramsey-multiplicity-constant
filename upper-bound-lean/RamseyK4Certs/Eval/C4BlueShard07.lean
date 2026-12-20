module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard24

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard07
open RamseyK4Certs.Eval.C4Common

def tasks_07_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(12,111,34,66,55,67), (12,112,35,66,56,67), (12,116,39,66,61,67), (12,155,33,72,54,64), (12,157,33,67,54,66), (13,15,31,36,52,57), (13,17,31,35,52,56), (13,106,35,62,56,70), (13,107,36,62,57,70), (13,109,37,62,60,70), (13,111,36,66,57,67), (13,113,35,66,56,67)]
public theorem thm_c4b_07_a : evalC4BlueList40 tasks_07_a 0 = 90135921810743053411208122424689910710550911498162597 := by decide +kernel
def tasks_07_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(13,116,37,66,60,67), (13,154,31,70,52,62), (13,157,31,67,52,66), (14,15,32,36,53,57), (14,16,32,34,53,55), (14,105,34,63,55,71), (14,107,36,63,57,71), (14,108,38,63,59,71), (14,112,36,66,57,67), (14,113,34,66,55,67), (14,116,38,66,59,67)]
public theorem thm_c4b_07_b : evalC4BlueList40 tasks_07_b 0 = 95597301498413577642959611026143225932486705821483248 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard07
