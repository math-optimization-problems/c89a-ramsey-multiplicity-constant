module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard04

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard00
open RamseyK4Certs.Eval.C4Common

def tasks_00_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,3,65,67,66,68), (0,4,62,71,63,70), (0,5,63,72,64,71), (0,6,62,72,64,70), (0,7,65,69,68,104), (0,8,66,69,67,104), (0,9,64,69,72,104), (0,10,62,69,70,104), (0,11,63,69,71,104), (0,12,64,67,66,72), (0,13,62,67,66,70), (0,14,63,67,66,71)]
public theorem thm_c4b_00_a : evalC4BlueList40 tasks_00_a 0 = 88420013627283639901008714960940534289406509944759031 := by decide +kernel
def tasks_00_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,15,64,68,65,72), (0,16,62,68,65,70), (0,17,63,68,65,71), (1,74,25,49,27,47), (1,76,19,43,21,41), (1,78,19,45,23,41), (1,80,21,45,23,43), (1,82,23,49,27,45), (1,84,21,49,27,43), (1,86,19,49,27,41), (1,88,23,47,25,45)]
public theorem thm_c4b_00_b : evalC4BlueList40 tasks_00_b 0 = 136137780863813967602839012489206132089310305166895875 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard00
