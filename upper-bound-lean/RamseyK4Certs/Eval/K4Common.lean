module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.DataDispatch
import RamseyK4Certs.Eval.LowerChecks

@[expose] public section

namespace RamseyK4Certs.Eval.K4Common
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData

def evalK4Task (t : Nat × Nat × Nat × Nat) : Nat :=
  match t with
  | (a, b, c, e) =>
    evalMacroK4Pre (W_q a) (W_q b)
      (spBlock (edgeId a b)) (spBlock (edgeId a c)) (spBlock (edgeId a e))
      (spW (edgeId b c)) (spW (edgeId b e)) (fce96 (edgeId c e))

def evalK4List : List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => evalK4List ts (Nat.add acc (evalK4Task t))

def evalK4Task20 (t : Nat × Nat × Nat × Nat) : Nat :=
  match t with
  | (a, b, c, e) =>
    evalMacroK4_20 (W_q a) (W_q b)
      (spBlock (edgeId a b)) (spBlock (edgeId a c)) (spBlock (edgeId a e))
      (spW (edgeId b c)) (spW (edgeId b e)) (spBlock (edgeId c e))

def evalK4List20 : List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => forceNat (Nat.add acc (evalK4Task20 t)) (fun acc' => evalK4List20 ts acc')

end RamseyK4Certs.Eval.K4Common
