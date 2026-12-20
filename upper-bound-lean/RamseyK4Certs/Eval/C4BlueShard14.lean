module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard28

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard14
open RamseyK4Certs.Eval.C4Common

def tasks_14_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(29,119,98,163,102,167), (29,121,98,165,100,167), (29,123,94,167,98,177), (29,125,94,165,100,177), (29,127,94,163,102,177), (29,129,96,167,98,175), (29,131,96,165,100,175), (29,133,96,163,102,175), (40,118,77,162,103,151), (40,120,79,162,103,149), (40,128,93,162,103,135), (40,134,87,162,103,141)]
public theorem thm_c4b_14_a : evalC4BlueList40 tasks_14_a 0 = 125803164185550937406894639522468661698162439681535245 := by decide +kernel
def tasks_14_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(40,161,77,149,79,151), (40,173,87,135,93,141), (40,179,77,141,87,151), (40,181,79,141,87,149), (40,185,77,135,93,151), (40,187,79,135,93,149), (41,117,76,163,102,152), (41,119,78,163,102,150), (41,127,92,163,102,136), (41,133,86,163,102,142), (41,160,76,150,78,152)]
public theorem thm_c4b_14_b : evalC4BlueList40 tasks_14_b 0 = 116019980968838039640611825229007915769022759825425642 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard14
