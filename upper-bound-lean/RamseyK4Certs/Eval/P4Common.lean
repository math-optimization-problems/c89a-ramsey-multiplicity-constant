module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.DataDispatch
import RamseyK4Certs.WitnessData.BlockCert08

@[expose] public section

namespace RamseyK4Certs.Eval.P4Common
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData

def zero40 : List Nat := List.replicate 40 0

def sumFwP4 (m00 m01 m02 m03 m10 m11 m12 m13 : Nat) : List (Nat × List Nat) → List Nat → List Nat
  | [], acc => acc
  | (a3, fw3) :: xs, acc =>
    if Nat.beq (getBit4 m00 m01 m02 m03 a3) 1 && Nat.beq (getBit4 m10 m11 m12 m13 a3) 1 then
      sumFwP4 m00 m01 m02 m03 m10 m11 m12 m13 xs (vecAdd acc fw3)
    else sumFwP4 m00 m01 m02 m03 m10 m11 m12 m13 xs acc

def evalP4OneDir (useRed : Bool) (swap : Bool) (a1 a2 : Nat) (spF : List (List Nat)) : Nat :=
  forceListHead (W_q a1) (fun wa1 =>
  forceListHead (W_q a2) (fun wa2 =>
    match mask4C useRed a1, mask4C useRed a2 with
    | (m10, m11, m12, m13), (m20, m21, m22, m23) =>
      let fwNbs2 := (nb_list a2).map (fun a3 => (a3, fwDir a2 a3))
      let rec go : List Nat → Nat → Nat
        | [], acc => acc
        | a0 :: xs, acc =>
          if Nat.beq (getBit4 m20 m21 m22 m23 a0) 1 then
            match mask4C useRed a0 with
            | (m00, m01, m02, m03) =>
              let accR := sumFwP4 m00 m01 m02 m03 m10 m11 m12 m13 fwNbs2 zero40
              let lhs := vecMul wa1 (fwDir a1 a0)
              let rhs := vecMul wa2 accR
              let term := if swap then spBilinear rhs spF lhs else spBilinear lhs spF rhs
              go xs (Nat.add acc term)
          else go xs acc
      go (nb_list a1) 0))

def evalP4Edge (e : Nat) : Nat × Nat :=
  match edgeEnds e with
  | (a1, a2) =>
    let sp := spBlock e
    let vb := Nat.add (evalP4OneDir false false a1 a2 sp) (evalP4OneDir false true a2 a1 sp)
    let vr := Nat.add (evalP4OneDir true false a1 a2 sp) (evalP4OneDir true true a2 a1 sp)
    (vb, vr)

def evalP4List : List Nat → Nat × Nat → Nat × Nat
  | [], acc => acc
  | e :: es, (ab, ar) =>
    match evalP4Edge e with
    | (vb, vr) => evalP4List es (Nat.add ab vb, Nat.add ar vr)

def sumFwP4F (m00 m01 m02 m03 m10 m11 m12 m13 : Nat) : List (Nat × List Nat) → List Nat → List Nat
  | [], acc => acc
  | (a3, fw3) :: xs, acc =>
    if Nat.beq (getBit4F m00 m01 m02 m03 a3) 1 && Nat.beq (getBit4F m10 m11 m12 m13 a3) 1 then
      sumFwP4F m00 m01 m02 m03 m10 m11 m12 m13 xs (vecAdd acc fw3)
    else sumFwP4F m00 m01 m02 m03 m10 m11 m12 m13 xs acc

def evalP4OneDir40 (useRed : Bool) (a1 a2 : Nat) (wa1 wa2 : List Nat) (cA cB : Nat)
    (fwNbs2 : List (Nat × List Nat)) : Nat :=
  match mask4C useRed a1, mask4C useRed a2 with
  | (m10, m11, m12, m13), (m20, m21, m22, m23) =>
    let rec go : List Nat → Nat → Nat
      | [], acc => acc
      | a0 :: xs, acc =>
        if Nat.beq (getBit4F m20 m21 m22 m23 a0) 1 then
          match mask4C useRed a0 with
          | (m00, m01, m02, m03) =>
            let accR := sumFwP4F m00 m01 m02 m03 m10 m11 m12 m13 fwNbs2 zero40
            if allZero accR then go xs acc
            else
              let lhs := vecMul wa1 (fwDir a1 a0)
              let rhs := vecMul wa2 accR
              forceNat (Nat.add acc (bilinear40 lhs cA cB rhs)) (fun acc' => go xs acc')
        else go xs acc
    go (nb_list a1) 0

def evalP4Edge40 (e : Nat) : Nat × Nat :=
  match edgeEnds e with
  | (a1, a2) =>
    forceNatList (W_q a1) (fun wa1 =>
    forceNatList (W_q a2) (fun wa2 =>
    forcePair (group20_40 (pA_rev e)) (fun rA rB =>
    forcePair (group20_40 (pA_fwd e)) (fun fA fB =>
    forceFwList ((nb_list a2).map (fun a3 => (a3, fwDir a2 a3))) (fun fw2 =>
    forceFwList ((nb_list a1).map (fun a3 => (a3, fwDir a1 a3))) (fun fw1 =>
      let vb := Nat.add (evalP4OneDir40 false a1 a2 wa1 wa2 rA rB fw2)
                        (evalP4OneDir40 false a2 a1 wa2 wa1 fA fB fw1)
      let vr := Nat.add (evalP4OneDir40 true a1 a2 wa1 wa2 rA rB fw2)
                        (evalP4OneDir40 true a2 a1 wa2 wa1 fA fB fw1)
      (vb, vr)))))))

def evalP4List40 : List Nat → Nat × Nat → Nat × Nat
  | [], acc => acc
  | e :: es, (ab, ar) =>
    match evalP4Edge40 e with
    | (vb, vr) =>
      forceNat (Nat.add ab vb) (fun ab' =>
      forceNat (Nat.add ar vr) (fun ar' => evalP4List40 es (ab', ar')))

end RamseyK4Certs.Eval.P4Common
