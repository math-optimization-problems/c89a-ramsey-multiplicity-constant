module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard14

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard09
open RamseyK4Certs.Eval.C4Common

def tasks_09_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(17,116,38,65,59,68), (17,153,35,71,56,63), (17,156,35,68,56,65), (18,115,77,149,79,151), (18,122,87,135,93,141), (18,124,77,141,87,151), (18,126,79,141,87,149), (18,130,77,135,93,151), (18,132,79,135,93,149), (18,169,77,162,103,151), (18,171,79,162,103,149), (18,183,93,162,103,135)]
public theorem thm_c4b_09_a : evalC4BlueList40 tasks_09_a 0 = 125526062644225210082214127571153659419356277199152057 := by decide +kernel
def tasks_09_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(18,189,87,162,103,141), (19,114,76,150,78,152), (19,121,86,136,92,142), (19,123,76,142,86,152), (19,125,78,142,86,150), (19,129,76,136,92,152), (19,131,78,136,92,150), (19,168,76,163,102,152), (19,170,78,163,102,150), (19,182,92,163,102,136), (19,188,86,163,102,142)]
public theorem thm_c4b_09_b : evalC4BlueList40 tasks_09_b 0 = 117655161232505288573231659135786896085517683210796370 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard09
