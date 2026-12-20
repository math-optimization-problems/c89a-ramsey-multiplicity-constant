module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard03

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard15
open RamseyK4Certs.Eval.C4Common

def tasks_15_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(41,172,86,136,92,142), (41,178,76,142,86,152), (41,180,78,142,86,150), (41,184,76,136,92,152), (41,186,78,136,92,150), (42,118,77,164,101,151), (42,122,81,164,101,147), (42,126,91,164,101,137), (42,132,85,164,101,143), (42,161,77,147,81,151), (42,171,85,137,91,143), (42,179,77,143,85,151)]
public theorem thm_c4b_15_a : evalC4BlueList40 tasks_15_a 0 = 132333170643573216918831132059241317177582981658872291 := by decide +kernel
def tasks_15_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(42,183,81,143,85,147), (42,185,77,137,91,151), (42,189,81,137,91,147), (43,117,76,165,100,152), (43,121,80,165,100,148), (43,125,90,165,100,138), (43,131,84,165,100,144), (43,160,76,148,80,152), (43,170,84,138,90,144), (43,178,76,144,84,152), (43,182,80,144,84,148)]
public theorem thm_c4b_15_b : evalC4BlueList40 tasks_15_b 0 = 121372803217066734605384364258038969157583854355900129 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard15
