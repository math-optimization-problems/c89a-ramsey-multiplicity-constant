module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard04

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard08
open RamseyK4Certs.Eval.K4Common

def tasks_08_a : List (Nat × Nat × Nat × Nat) := [(25,47,88,140), (25,47,90,138), (25,47,92,136), (25,47,94,177), (26,48,75,158), (26,48,83,145)]
public theorem thm_k4_08_a : evalK4List20 tasks_08_a 0 = 20214172724313706464614016653765529529172054771789148101759639486464 := by decide +kernel
def tasks_08_b : List (Nat × Nat × Nat × Nat) := [(26,48,85,143), (26,48,87,141), (26,48,97,174), (27,49,74,159), (27,49,82,146), (27,49,84,144)]
public theorem thm_k4_08_b : evalK4List20 tasks_08_b 0 = 20490387062290096577677835388252339950128664928255705315744942629186 := by decide +kernel
def tasks_08_c : List (Nat × Nat × Nat × Nat) := [(27,49,86,142), (27,49,96,175), (28,50,95,176), (28,50,97,174), (28,50,99,166), (28,50,101,164)]
public theorem thm_k4_08_c : evalK4List20 tasks_08_c 0 = 19343174902868428148249106360644744193844255876350425650208410866080 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard08
