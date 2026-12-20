module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard12

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard09
open RamseyK4Certs.Eval.K4Common

def tasks_09_a : List (Nat × Nat × Nat × Nat) := [(28,50,103,162), (29,51,94,177), (29,51,96,175), (29,51,98,167), (29,51,100,165), (29,51,102,163)]
public theorem thm_k4_09_a : evalK4List20 tasks_09_a 0 = 19881293764349841006188803232138813446258607346875223899526996455456 := by decide +kernel
def tasks_09_b : List (Nat × Nat × Nat × Nat) := [(74,114,159,160), (74,117,159,168), (74,119,159,170), (74,121,159,172), (75,115,158,161), (75,118,158,169)]
public theorem thm_k4_09_b : evalK4List20 tasks_09_b 0 = 19496888231422912195197131211089876711115517218638417162260159922176 := by decide +kernel
def tasks_09_c : List (Nat × Nat × Nat × Nat) := [(75,120,158,171), (75,122,158,173), (76,114,152,160), (76,117,152,168), (76,123,152,178), (76,129,152,184)]
public theorem thm_k4_09_c : evalK4List20 tasks_09_c 0 = 19988808907540075172104492430294745049769438818322342229135327232000 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard09
