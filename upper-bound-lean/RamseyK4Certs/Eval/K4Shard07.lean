module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard03

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard07
open RamseyK4Certs.Eval.K4Common

def tasks_07_a : List (Nat × Nat × Nat × Nat) := [(21,43,90,138), (21,43,100,165), (22,44,79,149), (22,44,81,147), (22,44,83,145), (22,44,89,139)]
public theorem thm_k4_07_a : evalK4List20 tasks_07_a 0 = 19345761178888284742524893657754528820830298211122296672570100940800 := by decide +kernel
def tasks_07_b : List (Nat × Nat × Nat × Nat) := [(22,44,99,166), (23,45,78,150), (23,45,80,148), (23,45,82,146), (23,45,88,140), (23,45,98,167)]
public theorem thm_k4_07_b : evalK4List20 tasks_07_b 0 = 19796318408063772205094683583125954514103465902014583623213037649920 := by decide +kernel
def tasks_07_c : List (Nat × Nat × Nat × Nat) := [(24,46,75,158), (24,46,89,139), (24,46,91,137), (24,46,93,135), (24,46,95,176), (25,47,74,159)]
public theorem thm_k4_07_c : evalK4List20 tasks_07_c 0 = 19801170258697246440010763966762299643075310194092261657956247928832 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard07
