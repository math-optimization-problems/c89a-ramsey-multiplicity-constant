module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.DataDispatch
import RamseyK4Certs.Eval.DiagCommon

@[expose] public section

namespace RamseyK4Certs.Eval.C4Common
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData

def evalC4BlueTask (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  match t with
  | (a, c, b1, b2, b3, b4) =>
    let wa := W_q a
    let wc := W_q c
    Nat.add
      (evalC4PairPre wa wc (pADir a b1) (pCDir b1 c) (pADir a b2) (pCDir b2 c))
      (evalC4PairPre wa wc (pADir a b3) (pCDir b3 c) (pADir a b4) (pCDir b4 c))

def evalC4BlueList : List (Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => evalC4BlueList ts (Nat.add acc (evalC4BlueTask t))

def evalC4RedTask (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  match t with
  | (a, c, b1, b2, b3, b4) =>
    evalC4K22Pre (W_q a) (W_q c)
      (pADir a b1) (pCDir b1 c) (pADir a b2) (pCDir b2 c)
      (pADir a b3) (pCDir b3 c) (pADir a b4) (pCDir b4 c)

def evalC4RedList : List (Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => evalC4RedList ts (Nat.add acc (evalC4RedTask t))

def evalC4BlueTask40 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  match t with
  | (a, c, b1, b2, b3, b4) =>
    forceNatList (W_q a) (fun wa =>
    forceNatList (W_q c) (fun wc =>
      Nat.add
        (evalC4Pair_40 wa wc (pADir a b1) (pCDir b1 c) (pADir a b2) (pCDir b2 c))
        (evalC4Pair_40 wa wc (pADir a b3) (pCDir b3 c) (pADir a b4) (pCDir b4 c))))

def evalC4BlueList40 : List (Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => forceNat (Nat.add acc (evalC4BlueTask40 t)) (fun acc' => evalC4BlueList40 ts acc')

def evalC4RedTask40 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Nat :=
  match t with
  | (a, c, b1, b2, b3, b4) =>
    evalC4K22_40 (W_q a) (W_q c)
      (pADir a b1) (pCDir b1 c) (pADir a b2) (pCDir b2 c)
      (pADir a b3) (pCDir b3 c) (pADir a b4) (pCDir b4 c)

def evalC4RedList40 : List (Nat × Nat × Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => forceNat (Nat.add acc (evalC4RedTask40 t)) (fun acc' => evalC4RedList40 ts acc')

end RamseyK4Certs.Eval.C4Common
