module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard09

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard06
open RamseyK4Certs.Eval.K4Common

def tasks_06_a : List (Nat × Nat × Nat × Nat) := [(18,40,77,151), (18,40,79,149), (18,40,87,141), (18,40,93,135), (18,40,103,162), (19,41,76,152)]
public theorem thm_k4_06_a : evalK4List20 tasks_06_a 0 = 18728358222230431626229572414478056142452068607514289106495764008064 := by decide +kernel
def tasks_06_b : List (Nat × Nat × Nat × Nat) := [(19,41,78,150), (19,41,86,142), (19,41,92,136), (19,41,102,163), (20,42,77,151), (20,42,81,147)]
public theorem thm_k4_06_b : evalK4List20 tasks_06_b 0 = 18887912621862405396278068306828224515990805067039362283352327569524 := by decide +kernel
def tasks_06_c : List (Nat × Nat × Nat × Nat) := [(20,42,85,143), (20,42,91,137), (20,42,101,164), (21,43,76,152), (21,43,80,148), (21,43,84,144)]
public theorem thm_k4_06_c : evalK4List20 tasks_06_c 0 = 18529762122020315375632393041439708998760693243694700118831696800448 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard06
