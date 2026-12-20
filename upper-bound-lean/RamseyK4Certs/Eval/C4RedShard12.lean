module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard15

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard12
open RamseyK4Certs.Eval.C4Common

def tasks_12_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(78,102,19,170,41,119), (78,138,119,125,170,180), (78,144,119,131,170,186), (78,159,114,119,160,170), (78,165,125,186,131,180), (78,175,114,186,131,160), (78,177,114,180,125,160), (78,191,19,45,23,41), (79,81,22,115,44,161), (79,83,22,126,44,181), (79,87,18,126,40,181), (79,89,22,132,44,187)]
public theorem thm_c4r_12_a : evalC4RedList40 tasks_12_a 0 = 347017154469176745787823940735181823807176229538800681 := by decide +kernel
def tasks_12_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(79,93,18,132,40,187), (79,99,22,171,44,120), (79,103,18,171,40,120), (79,137,120,126,171,181), (79,143,120,132,171,187), (79,158,115,120,161,171), (79,164,126,187,132,181), (79,174,115,187,132,161), (79,176,115,181,126,161), (79,190,18,44,22,40), (80,82,23,127,45,182)]
public theorem thm_c4r_12_b : evalC4RedList40 tasks_12_b 0 = 320113629034225104248580468751792564073123895892901309 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard12
