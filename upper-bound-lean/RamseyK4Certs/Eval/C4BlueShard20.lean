module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard16

@[expose] public section

namespace RamseyK4Certs.Eval.C4BlueShard20
open RamseyK4Certs.Eval.C4Common

def tasks_20_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(73,111,63,67,66,71), (73,112,62,67,66,70), (73,113,64,67,66,72), (73,116,65,67,66,68), (73,153,63,69,71,104), (73,154,62,69,70,104), (73,155,64,69,72,104), (73,156,65,69,68,104), (73,157,66,69,67,104), (74,76,114,117,160,168), (74,78,114,119,160,170)]
public theorem thm_c4b_20_a : evalC4BlueList40 tasks_20_a 0 = 84413438381574577183333240096872285152085846740086082 := by decide +kernel
def tasks_20_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(74,80,114,121,160,172), (74,98,119,172,121,170), (74,100,117,172,121,168), (74,102,117,170,119,168), (75,77,115,118,161,169), (75,79,115,120,161,171), (75,81,115,122,161,173), (75,99,120,173,122,171), (75,101,118,173,122,169), (75,103,118,171,120,169), (76,82,117,129,168,184)]
public theorem thm_c4b_20_b : evalC4BlueList40 tasks_20_b 0 = 109023343526840230388793653796910194987680725039815455 := by decide +kernel

end RamseyK4Certs.Eval.C4BlueShard20
