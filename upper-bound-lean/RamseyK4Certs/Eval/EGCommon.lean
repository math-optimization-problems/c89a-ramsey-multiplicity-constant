module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.DataDispatch
public import RamseyK4Certs.WitnessData.MacroAccelDataB

@[expose] public section

namespace RamseyK4Certs.Eval.EGCommon
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData
open RamseyK4Certs.WitnessData.MacroAccelDataB

def zero40 : List Nat := List.replicate 40 0

def commonNbs (a0 a2 : Nat) : List Nat :=
  (nb_list a0).filter (fun x => isFrac a2 x)

def countCommon3 (useRed : Bool) (a0 a1 a2 : Nat) : Nat :=
  match mask4C useRed a0, mask4C useRed a1, mask4C useRed a2 with
  | (x0, x1, x2, x3), (y0, y1, y2, y3), (z0, z1, z2, z3) =>
    let rec go : Nat → List Nat → Nat → Nat
      | _, [], acc => acc
      | a3, w :: ws, acc =>
        if Nat.beq (getBit4 x0 x1 x2 x3 a3) 1 &&
           Nat.beq (getBit4 y0 y1 y2 y3 a3) 1 &&
           Nat.beq (getBit4 z0 z1 z2 z3 a3) 1 then
          go (Nat.add a3 1) ws (Nat.add acc w)
        else
          go (Nat.add a3 1) ws acc
    go 0 W_macro_list 0

def pawVec (useRed : Bool) (apex other a1 : Nat) : List Nat :=
  match mask4C useRed other, mask4C useRed a1 with
  | (o0, o1, o2, o3), (m0, m1, m2, m3) =>
    let rec go : List Nat → List Nat → List Nat
      | [], acc => acc
      | a3 :: xs, acc =>
        if Nat.beq (getBit4 o0 o1 o2 o3 a3) 1 && Nat.beq (getBit4 m0 m1 m2 m3 a3) 1 then
          go xs (vecAdd acc (fwDir apex a3))
        else go xs acc
    go (nb_list apex) zero40

def buildBitMasks (useRed : Bool) (upperOnly : Bool) (cn : List Nat) : List Nat :=
  let rec rowMask (i : Nat) (m0 m1 m2 m3 : Nat) : Nat → List Nat → Nat → Nat
    | _, [], m => m
    | j, y :: ys, m =>
      let ok := (if upperOnly then Nat.ble (Nat.add i 1) j else true) &&
                Nat.beq (getBit4 m0 m1 m2 m3 y) 1
      rowMask i m0 m1 m2 m3 (Nat.add j 1) ys (if ok then Nat.add m (Nat.shiftLeft 1 j) else m)
  let rec go : Nat → List Nat → List Nat
    | _, [] => []
    | i, x :: xs =>
      match mask4C useRed x with
      | (m0, m1, m2, m3) => rowMask i m0 m1 m2 m3 0 cn 0 :: go (Nat.add i 1) xs
  go 0 cn

def evalEGEdgeById (e : Nat) : (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match edgeEnds e with
  | (a0, a2) =>
    let cn := commonNbs a0 a2
    let pAs := cn.map (fun a1 => pADir a0 a1)
    let pCs := cn.map (fun a1 => pCDir a1 a2)
    let mkB := cn.map (fun a1 => countCommon3 false a0 a1 a2)
    let mkR := cn.map (fun a1 => countCommon3 true a0 a1 a2)
    let p0Bs := cn.map (fun a1 => pawVec false a0 a2 a1)
    let p0Rs := cn.map (fun a1 => pawVec true a0 a2 a1)
    let p2Bs := cn.map (fun a1 => pawVec false a2 a0 a1)
    let p2Rs := cn.map (fun a1 => pawVec true a2 a0 a1)
    let dmB := buildBitMasks false false cn
    let dmR := buildBitMasks true false cn
    let c4R := if inCoverRedp a0 a2 then buildBitMasks true true cn else []
    evalEGEdgePre (W_q a0) (W_q a2) (spBlock e) pAs pCs p0Bs p0Rs p2Bs p2Rs mkB mkR dmB dmR c4R

def evalEGList : List Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat) →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | [], acc => acc
  | e :: es, (a1, a2, a3, a4, a5, a6, a7) =>
    match evalEGEdgeById e with
    | (b1, b2, b3, b4, b5, b6, b7) =>
      evalEGList es (Nat.add a1 b1, Nat.add a2 b2, Nat.add a3 b3,
        Nat.add a4 b4, Nat.add a5 b5, Nat.add a6 b6, Nat.add a7 b7)

def countCommon3B (useRed : Bool) (a0 a1 a2 : Nat) : Nat :=
  match mask4C useRed a0, mask4C useRed a1, mask4C useRed a2 with
  | (x0, x1, x2, x3), (y0, y1, y2, y3), (z0, z1, z2, z3) =>
    Nat.add (Nat.add (sumWord3 x0 y0 z0 wm30_0 0) (sumWord3 x1 y1 z1 wm30_1 0))
            (Nat.add (sumWord3 x2 y2 z2 wm30_2 0) (sumWord3 x3 y3 z3 wm30_3 0))

def pawVecR (apex other a1 : Nat) : List Nat :=
  match mask4R other, mask4R a1 with
  | (o0, o1, o2, o3), (m0, m1, m2, m3) =>
    let rec go : List Nat → List Nat → List Nat
      | [], acc => acc
      | a3 :: xs, acc =>
        if Nat.beq (getBit4F o0 o1 o2 o3 a3) 1 && Nat.beq (getBit4F m0 m1 m2 m3 a3) 1 then
          go xs (vecAdd acc (fwDir apex a3))
        else go xs acc
    go (nb_list apex) zero40

def evalEG2CPS (e : Nat) : (Nat × Nat × Nat × Nat × Nat × Nat) :=
  match edgeEnds e with
  | (a0, a2) =>
    let hasC4 := Nat.beq (Nat.mod (Nat.div (coverRedp_row a0) (pow2_192 a2)) 2) 1
    let fr2 := isFrac_row a2
    match (nb_list a0).filter (fun x => Nat.beq (Nat.mod (Nat.div fr2 (pow2_192 x)) 2) 1) with
    | [n0, n1] =>
      forceNat (countCommon3B false a0 n0 a2) (fun mkB0 =>
      forceNat (countCommon3B false a0 n1 a2) (fun mkB1 =>
      forceNat (countCommon3B true a0 n0 a2) (fun mkR0 =>
      forceNat (countCommon3B true a0 n1 a2) (fun mkR1 =>
      forceNatList (pawVecR a0 a2 n0) (fun p0R0 =>
      forceNatList (pawVecR a0 a2 n1) (fun p0R1 =>
      forceNatList (pawVecR a2 a0 n0) (fun p2R0 =>
      forceNatList (pawVecR a2 a0 n1) (fun p2R1 =>
      forcePair (group20_40 (pCDir n0 a2)) (fun c0A c0B =>
      forcePair (group20_40 (pCDir n1 a2)) (fun c1A c1B =>
        match split5N (zip3N (W_q a2) p2R0 p2R1) with
        | [t0, t1, t2, t3, t4, t5, t6, t7] =>
          eg2RowsCPS hasC4 mkB0 mkB1 mkR0 mkR1 c0A c0B c1A c1B t0 t1 t2 t3 t4 t5 t6 t7
            (W_q a0) (spBlock e) (pADir a0 n0) (pADir a0 n1) p0R0 p0R1 0 0 0 0 0 0
        | _ => (0, 0, 0, 0, 0, 0)))))))))))
    | _ => (0, 0, 0, 0, 0, 0)

def evalEG12CPS (e : Nat) : List Nat → (Nat × Nat × Nat × Nat × Nat × Nat)
  | [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11] =>
    match edgeEnds e with
    | (a0, a2) =>
      let hasC4 := Nat.beq (Nat.mod (Nat.div (coverRedp_row a0) (pow2_192 a2)) 2) 1
      let ord := [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
      forceNatList (ord.map (fun a1 => countCommon3B false a0 a1 a2)) (fun mkB =>
      forceNatList (ord.map (fun a1 => countCommon3B true a0 a1 a2)) (fun mkR =>
      forceVecList (transpose12 (pADir a0 n0) (pADir a0 n1) (pADir a0 n2) (pADir a0 n3) (pADir a0 n4) (pADir a0 n5)
                                (pADir a0 n6) (pADir a0 n7) (pADir a0 n8) (pADir a0 n9) (pADir a0 n10) (pADir a0 n11)) (fun pAT =>
      forceVecList (transpose12 (pawVecR a0 a2 n0) (pawVecR a0 a2 n1) (pawVecR a0 a2 n2) (pawVecR a0 a2 n3)
                                (pawVecR a0 a2 n4) (pawVecR a0 a2 n5) (pawVecR a0 a2 n6) (pawVecR a0 a2 n7)
                                (pawVecR a0 a2 n8) (pawVecR a0 a2 n9) (pawVecR a0 a2 n10) (pawVecR a0 a2 n11)) (fun p0RT =>
      forceVecList (transpose12 (pawVecR a2 a0 n0) (pawVecR a2 a0 n1) (pawVecR a2 a0 n2) (pawVecR a2 a0 n3)
                                (pawVecR a2 a0 n4) (pawVecR a2 a0 n5) (pawVecR a2 a0 n6) (pawVecR a2 a0 n7)
                                (pawVecR a2 a0 n8) (pawVecR a2 a0 n9) (pawVecR a2 a0 n10) (pawVecR a2 a0 n11)) (fun p2RT =>
      forcePair (group20_40 (pCDir n0 a2)) (fun c0A c0B =>
      forcePair (group20_40 (pCDir n1 a2)) (fun c1A c1B =>
      forcePair (group20_40 (pCDir n2 a2)) (fun c2A c2B =>
      forcePair (group20_40 (pCDir n3 a2)) (fun c3A c3B =>
      forcePair (group20_40 (pCDir n4 a2)) (fun c4A c4B =>
      forcePair (group20_40 (pCDir n5 a2)) (fun c5A c5B =>
      forcePair (group20_40 (pCDir n6 a2)) (fun c6A c6B =>
      forcePair (group20_40 (pCDir n7 a2)) (fun c7A c7B =>
      forcePair (group20_40 (pCDir n8 a2)) (fun c8A c8B =>
      forcePair (group20_40 (pCDir n9 a2)) (fun c9A c9B =>
      forcePair (group20_40 (pCDir n10 a2)) (fun c10A c10B =>
      forcePair (group20_40 (pCDir n11 a2)) (fun c11A c11B =>
        match split5M2 (zip2M (W_q a2) p2RT) with
        | [t0, t1, t2, t3, t4, t5, t6, t7] =>
          eg12RowsCPS hasC4 mkB mkR t0 t1 t2 t3 t4 t5 t6 t7
            c0A c1A c2A c3A c4A c5A c6A c7A c8A c9A c10A c11A
            c0B c1B c2B c3B c4B c5B c6B c7B c8B c9B c10B c11B
            (W_q a0) (spBlock e) pAT p0RT 0 0 0 0 0 0
        | _ => (0, 0, 0, 0, 0, 0))))))))))))))))))
  | _ => (0, 0, 0, 0, 0, 0)

def evalEG2List : List Nat → (Nat × Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat × Nat)
  | [], acc => acc
  | e :: es, acc => evalEG2List es (add6F acc (evalEG2CPS e))

end RamseyK4Certs.Eval.EGCommon
