module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard07

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard01
open RamseyK4Certs.Eval.C4Common

def tasks_01_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(1,90,21,47,25,43), (1,92,19,47,25,41), (1,94,25,29,47,51), (1,96,27,29,49,51), (1,98,23,29,45,51), (1,100,21,29,43,51), (1,102,19,29,41,51), (2,75,24,48,26,46), (2,77,18,42,20,40), (2,79,18,44,22,40), (2,81,20,44,22,42), (2,83,22,48,26,44)]
public theorem thm_c4b_01_a : evalC4BlueList40 tasks_01_a 0 = 124558461854673591816045163839652616706259557265705839 := by decide +kernel
def tasks_01_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(2,85,20,48,26,42), (2,87,18,48,26,40), (2,89,22,46,24,44), (2,91,20,46,24,42), (2,93,18,46,24,40), (2,95,24,28,46,50), (2,97,26,28,48,50), (2,99,22,28,44,50), (2,101,20,28,42,50), (2,103,18,28,40,50), (3,4,30,39,58,61)]
public theorem thm_c4b_01_b : evalC4BlueList40 tasks_01_b 0 = 108531837221084504257701185235086423777000151208314171 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard01
