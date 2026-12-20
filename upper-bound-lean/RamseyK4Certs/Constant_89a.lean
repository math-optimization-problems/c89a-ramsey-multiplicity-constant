module

public import Mathlib.Tactic.NormNum
public import RamseyK4Certs.Assembly


@[expose] public section

namespace RamseyK4Certs

open RamseyK4Certs.WitnessData

theorem c89a_le_exact :
    ramseyMultiplicityK4 ≤
      (1347908690412308066654391025445228768846182874475220525538088850924656102407 : ℝ) /
        44723324857499088630017415751205910180002103085636290898536363352672413155328 := by
  have hle := ramseyMultiplicityK4_le_c89a_subgraphs
  rw [thm_subgraph_repEmpty_redp, thm_subgraph_repK2_redp, thm_subgraph_rep2K2_redp,
      thm_subgraph_repP3_redp, thm_subgraph_repK13_redp, thm_subgraph_repP4_redp,
      thm_subgraph_repK3_redp, thm_subgraph_repC4_redp, thm_subgraph_repPaw_redp,
      thm_subgraph_repDiam_redp, thm_subgraph_repK4_redp,
      thm_subgraph_repEmpty_blue, thm_subgraph_repK2_blue, thm_subgraph_rep2K2_blue,
      thm_subgraph_repP3_blue, thm_subgraph_repK13_blue, thm_subgraph_repP4_blue,
      thm_subgraph_repK3_blue, thm_subgraph_repC4_blue, thm_subgraph_repPaw_blue,
      thm_subgraph_repDiam_blue, thm_subgraph_repK4_blue] at hle
  have hD : (D_DEN : ℤ) = 16777216 := by exact_mod_cast (rfl : D_DEN = 16777216)
  have hDr : (D_DEN : ℝ) = 16777216 := by exact_mod_cast (rfl : D_DEN = 16777216)
  have hWr : (W_TOT : ℝ) = 503316504 := by exact_mod_cast (rfl : W_TOT = 503316504)
  rw [hD, hDr, hWr] at hle
  refine le_trans hle ?_
  norm_num

theorem c89a_le_decimal_ub :
    ramseyMultiplicityK4 ≤ (301388301229196 : ℝ) / 10000000000000000 := by
  refine le_trans c89a_le_exact ?_
  norm_num

theorem c89a_strictly_improves_iqb2026 :
    ramseyMultiplicityK4 <
      (3402599865074642607619208992710681433031188189 : ℝ) /
        112897522567561279654024573755282330124025856000 := by
  refine lt_of_le_of_lt c89a_le_exact ?_
  norm_num

theorem c89a_strictly_improves_sta2026 :
    ramseyMultiplicityK4 <
      (544416702963479534354424655876570459894446711323 : ℝ) /
        18063603610809804744643931800845172819844136960000 := by
  refine lt_of_le_of_lt c89a_le_exact ?_
  norm_num

end RamseyK4Certs
