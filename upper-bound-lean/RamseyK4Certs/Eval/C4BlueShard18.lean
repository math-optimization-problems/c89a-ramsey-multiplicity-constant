module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard26

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard18
open RamseyK4Certs.Eval.C4Common

def tasks_18_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(48,132,85,174,97,143), (48,134,87,174,97,141), (48,169,75,145,83,158), (48,171,75,143,85,158), (48,173,75,141,87,158), (48,179,85,141,87,143), (48,181,83,141,87,145), (48,183,83,143,85,145), (49,114,74,175,96,159), (49,129,82,175,96,146), (49,131,84,175,96,144)]
public theorem thm_c4b_18_a : evalC4BlueList40 tasks_18_a 0 = 112067610622009287481902789718898718153712730444692686 := by decide +kernel
def tasks_18_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(49,133,86,175,96,142), (49,168,74,146,82,159), (49,170,74,144,84,159), (49,172,74,142,86,159), (49,178,84,142,86,144), (49,180,82,142,86,146), (49,182,82,144,84,146), (50,161,95,174,97,176), (50,169,101,162,103,164), (50,171,99,162,103,166), (50,173,99,164,101,166)]
public theorem thm_c4b_18_b : evalC4BlueList40 tasks_18_b 0 = 116323359281452322904565026164722598247419487723488806 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard18
