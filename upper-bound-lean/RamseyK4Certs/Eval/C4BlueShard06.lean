module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard18

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard06
open RamseyK4Certs.Eval.C4Common

def tasks_06_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(10,109,34,70,55,62), (10,112,31,70,52,62), (10,153,39,69,61,104), (10,155,38,69,59,104), (10,156,34,69,55,104), (10,157,31,69,52,104), (11,12,35,61,39,56), (11,13,35,60,37,56), (11,15,32,61,39,53), (11,16,32,60,37,53), (11,105,37,71,60,63), (11,107,39,71,61,63)]
public theorem thm_c4b_06_a : evalC4BlueList40 tasks_06_a 0 = 111659935030698082682903255156546356728548047627170624 := by decide +kernel
def tasks_06_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(11,108,35,71,56,63), (11,111,32,71,53,63), (11,154,39,69,61,104), (11,155,37,69,60,104), (11,156,35,69,56,104), (11,157,32,69,53,104), (12,16,33,34,54,55), (12,17,33,35,54,56), (12,105,34,64,55,72), (12,106,35,64,56,72), (12,110,39,64,61,72)]
public theorem thm_c4b_06_b : evalC4BlueList40 tasks_06_b 0 = 96326523295769773016522318893868821998590061346880666 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard06
