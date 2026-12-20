module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard15

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard13
open RamseyK4Certs.Eval.C4Common

def tasks_13_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(80,84,21,127,43,182), (80,88,23,133,45,188), (80,90,21,133,43,188), (80,98,23,172,45,121), (80,100,21,172,43,121), (80,136,121,127,172,182), (80,142,121,133,172,188), (80,159,114,121,160,172), (80,163,127,188,133,182), (80,175,114,188,133,160), (80,177,114,182,127,160), (80,191,21,45,23,43)]
public theorem thm_c4r_13_a : evalC4RedList40 tasks_13_a 0 = 350011167777194696998594700817418246566628792140123820 := by decide +kernel
def tasks_13_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(81,83,22,128,44,183), (81,85,20,128,42,183), (81,89,22,134,44,189), (81,91,20,134,42,189), (81,99,22,173,44,122), (81,101,20,173,42,122), (81,135,122,128,173,183), (81,141,122,134,173,189), (81,158,115,122,161,173), (81,162,128,189,134,183), (81,174,115,189,134,161)]
public theorem thm_c4r_13_b : evalC4RedList40 tasks_13_b 0 = 321286407146385535433431300801954004305235607539695962 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard13
