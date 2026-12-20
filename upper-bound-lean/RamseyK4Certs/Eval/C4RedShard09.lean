module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4RedShard27

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard09
open RamseyK4Certs.Eval.C4Common

def tasks_09_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(17,154,31,59,38,52), (17,155,33,59,38,54), (17,157,31,54,33,52), (74,82,27,117,49,168), (74,84,27,119,49,170), (74,86,27,121,49,172), (74,88,25,117,47,168), (74,90,25,119,47,170), (74,92,25,121,47,172), (74,94,25,160,47,114), (74,96,27,160,49,114), (74,148,114,121,160,172)]
public theorem thm_c4r_09_a : evalC4RedList40 tasks_09_a 0 = 362705346359592571797314875692337795179161950347121329 := by decide +kernel
def tasks_09_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(74,150,114,119,160,170), (74,152,114,117,160,168), (74,163,117,170,119,168), (74,165,117,172,121,168), (74,167,119,172,121,170), (74,191,25,49,27,47), (75,83,26,118,48,169), (75,85,26,120,48,171), (75,87,26,122,48,173), (75,89,24,118,46,169), (75,91,24,120,46,171)]
public theorem thm_c4r_09_b : evalC4RedList40 tasks_09_b 0 = 321225522336194926506581364767701561996789892786569540 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard09
