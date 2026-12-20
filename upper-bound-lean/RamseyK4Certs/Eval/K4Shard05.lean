module

public import RamseyK4Certs.Eval.K4Common
import RamseyK4Certs.Eval.K4Shard14

@[expose] public section

namespace RamseyK4Certs.Eval.K4Shard05
open RamseyK4Certs.Eval.K4Common

def tasks_05_a : List (Nat × Nat × Nat × Nat) := [(15,31,52,110), (15,32,53,110), (15,36,57,110), (15,39,61,110), (15,64,72,110), (15,65,68,110)]
public theorem thm_k4_05_a : evalK4List20 tasks_05_a 0 = 23104279618540572779930600766117023259368427054366918313792063406080 := by decide +kernel
def tasks_05_b : List (Nat × Nat × Nat × Nat) := [(16,32,53,109), (16,33,54,109), (16,34,55,109), (16,37,60,109), (16,62,70,109), (16,65,68,109)]
public theorem thm_k4_05_b : evalK4List20 tasks_05_b 0 = 22657901433515270025611040292934236609280364857358575359455520629360 := by decide +kernel
def tasks_05_c : List (Nat × Nat × Nat × Nat) := [(17,31,52,108), (17,33,54,108), (17,35,56,108), (17,38,59,108), (17,63,71,108), (17,65,68,108)]
public theorem thm_k4_05_c : evalK4List20 tasks_05_c 0 = 23343410689799092502262527004254749787365798154466949570265891209216 := by decide +kernel

end RamseyK4Certs.Eval.K4Shard05
