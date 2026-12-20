module

public import RamseyK4Certs.Eval.C4Common
import RamseyK4Certs.Eval.C4BlueShard02

@[expose] public section

namespace RamseyK4Certs.Eval.C4RedShard23
open RamseyK4Certs.Eval.C4Common

def tasks_23_a : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(101,145,118,181,126,169), (101,149,126,187,132,181), (101,158,118,173,122,169), (101,190,20,28,42,50), (102,138,119,188,133,170), (102,140,117,188,133,168), (102,144,119,182,127,170), (102,146,117,182,127,168), (102,148,127,188,133,182), (102,159,117,170,119,168), (102,191,19,29,41,51)]
public theorem thm_c4r_23_a : evalC4RedList40 tasks_23_a 0 = 314493212972878253859132487051243080390706813797373411 := by decide +kernel
def tasks_23_b : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(103,137,120,189,134,171), (103,139,118,189,134,169), (103,143,120,183,128,171), (103,145,118,183,128,169), (103,147,128,189,134,183), (103,158,118,171,120,169), (103,190,18,28,40,50), (105,106,30,64,58,72), (105,107,30,63,58,71), (105,108,31,63,52,71), (105,110,31,64,52,72)]
public theorem thm_c4r_23_b : evalC4RedList40 tasks_23_b 0 = 335741070604208097137040974286331834058785666848573048 := by decide +kernel

end RamseyK4Certs.Eval.C4RedShard23
