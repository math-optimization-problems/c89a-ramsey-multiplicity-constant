module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard17

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard24
open RamseyK4Certs.Eval.C4Common

def tasks_24_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(90,98,119,184,129,170), (90,102,119,188,133,170), (91,97,130,189,134,185), (91,99,120,185,130,171), (91,103,120,189,134,171), (92,96,129,186,131,184), (92,98,121,184,129,172), (92,100,121,186,131,172), (93,97,130,187,132,185), (93,99,122,185,130,173), (93,101,122,187,132,173)]
public theorem thm_c4b_24_a : evalC4BlueList40 tasks_24_a 0 = 117363708121829484652553875454337414441007995413567352 := by decide +kernel
def tasks_24_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(105,109,34,37,55,60), (105,112,31,37,52,60), (105,116,30,37,58,60), (105,154,31,55,34,52), (105,156,30,55,34,58), (105,157,30,52,31,58), (106,108,35,38,56,59), (106,111,32,38,53,59), (106,116,30,38,58,59), (106,153,32,56,35,53), (106,156,30,56,35,58)]
public theorem thm_c4b_24_b : evalC4BlueList40 tasks_24_b 0 = 115753013732969521061343356120848324679579312606308115 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard24
