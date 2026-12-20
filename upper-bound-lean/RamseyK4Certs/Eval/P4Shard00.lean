module

public import RamseyK4Certs.Eval.P4Common
import RamseyK4Certs.Eval.P4Shard09

@[expose] public section

namespace RamseyK4Certs.Eval.P4Shard00
open RamseyK4Certs.Eval.P4Common

def edges_00_a : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
public theorem thm_p4_00_a : evalP4List40 edges_00_a (0, 0) = (2298148672837184599258540018609419577312881718630, 3804533940007905572716765465758340002963838773018) := by decide +kernel
def edges_00_b : List Nat := [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
public theorem thm_p4_00_b : evalP4List40 edges_00_b (0, 0) = (2298467010582226094911878496573469266754684210894, 3804966896193620751986974087261826527627988473698) := by decide +kernel
def edges_00_c : List Nat := [52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]
public theorem thm_p4_00_c : evalP4List40 edges_00_c (0, 0) = (2297045157822429110132857086770920411559247699902, 3801508523789425789827469580334796837748397805722) := by decide +kernel

end RamseyK4Certs.Eval.P4Shard00
