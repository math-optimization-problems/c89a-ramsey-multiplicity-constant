module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard27

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard13
open RamseyK4Certs.Eval.C4Common

def tasks_13_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(26,189,87,174,97,141), (27,117,74,146,82,159), (27,119,74,144,84,159), (27,121,74,142,86,159), (27,123,84,142,86,144), (27,125,82,142,86,146), (27,127,82,144,84,146), (27,160,74,175,96,159), (27,184,82,175,96,146), (27,186,84,175,96,144), (27,188,86,175,96,142), (28,115,95,174,97,176)]
public theorem thm_c4b_13_a : evalC4BlueList40 tasks_13_a 0 = 124324148235471815937838797601872919108711328269313675 := by decide +kernel
def tasks_13_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(28,118,101,162,103,164), (28,120,99,162,103,166), (28,122,99,164,101,166), (28,124,95,166,99,176), (28,126,95,164,101,176), (28,128,95,162,103,176), (28,130,97,166,99,174), (28,132,97,164,101,174), (28,134,97,162,103,174), (29,114,94,175,96,177), (29,117,100,163,102,165)]
public theorem thm_c4b_13_b : evalC4BlueList40 tasks_13_b 0 = 116872902665520361223634946057351798412874926063293450 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard13
