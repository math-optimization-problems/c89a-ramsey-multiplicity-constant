module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.MacroAccelDataB
public import RamseyK4Certs.WitnessData.MacroAccelDataR
public import RamseyK4Certs.WitnessData.MacroAccelDataS1
public import RamseyK4Certs.Eval.LowerChecks
import RamseyK4Certs.Eval.EGCommon

@[expose] public section

namespace RamseyK4Certs.Eval.LowerMacro
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData
open RamseyK4Certs.WitnessData.MacroAccelDataB
open RamseyK4Certs.WitnessData.MacroAccelDataR
open RamseyK4Certs.WitnessData.MacroAccelDataS1
open RamseyK4Certs.Eval.LowerChecks

abbrev fwFwdLocal := LowerChecks.fwFwdLocal
abbrev fwRevLocal := LowerChecks.fwRevLocal
abbrev fwDirLocal := LowerChecks.fwDirLocal
abbrev checkWMList := LowerChecks.checkWMList
abbrev checkMask4Row := LowerChecks.checkMask4Row
abbrev checkMask4All := LowerChecks.checkMask4All
abbrev sumListNat := LowerChecks.sumListNat
abbrev checkWeights := LowerChecks.checkWeights
abbrev checkGraphSymm := LowerChecks.checkGraphSymm
abbrev checkEdgeMap := LowerChecks.checkEdgeMap
abbrev checkNbList := LowerChecks.checkNbList
abbrev thm_checkWMList := LowerChecks.thm_checkWMList
abbrev thm_checkMask4 := LowerChecks.thm_checkMask4
abbrev thm_checkWeights := LowerChecks.thm_checkWeights
abbrev thm_checkGraphSymm := LowerChecks.thm_checkGraphSymm
abbrev thm_checkEdgeMap := LowerChecks.thm_checkEdgeMap
abbrev thm_checkNbList := LowerChecks.thm_checkNbList

def buildComm (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | c, wc :: ws =>
    if Nat.beq (getBit4 a0 a1 a2 a3 c) 1 && Nat.beq (getBit4 b0 b1 b2 b3 c) 1 then
      (c, wc) :: buildComm a0 a1 a2 a3 b0 b1 b2 b3 (Nat.add c 1) ws
    else
      buildComm a0 a1 a2 a3 b0 b1 b2 b3 (Nat.add c 1) ws

def sumMaskW (mc0 mc1 mc2 mc3 : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (e, we) :: rest, acc =>
    if Nat.beq (getBit4 mc0 mc1 mc2 mc3 e) 1 then
      sumMaskW mc0 mc1 mc2 mc3 rest (Nat.add acc we)
    else
      sumMaskW mc0 mc1 mc2 mc3 rest acc

def evalH0Comm (useRed : Bool) (a b : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (c, wc) :: rest, acc =>
    match mask4C useRed c with
    | (mc0, mc1, mc2, mc3) =>
      let gtSum := sumMaskW mc0 mc1 mc2 mc3 rest 0
      let diagOk := Nat.beq (getBit4 mc0 mc1 mc2 mc3 c) 1
      let eqAB := Nat.beq a b
      let eqBC := Nat.beq b c
      let wEq := if eqAB then (if eqBC then 1 else 6) else (if eqBC then 4 else 12)
      let wGt := if eqAB then (if eqBC then 4 else 12) else (if eqBC then 12 else 24)
      let term := Nat.add (if diagOk then Nat.mul wEq wc else 0) (Nat.mul wGt gtSum)
      evalH0Comm useRed a b rest (Nat.add acc (Nat.mul wc term))

def evalH0Slice (useRed : Bool) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | rem + 1, a, wa :: was, acc =>
    match mask4C useRed a with
    | (ma0, ma1, ma2, ma3) =>
      let rec goB : Nat → List Nat → Nat → Nat
        | _, [], bAcc => bAcc
        | b, wb :: wbs, bAcc =>
          if Nat.beq (getBit4 ma0 ma1 ma2 ma3 b) 1 then
            match mask4C useRed b with
            | (mb0, mb1, mb2, mb3) =>
              let comm := buildComm ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 b (wb :: wbs)
              let cAcc := evalH0Comm useRed a b comm 0
              goB (Nat.add b 1) wbs (Nat.add bAcc (Nat.mul wb cAcc))
          else
            goB (Nat.add b 1) wbs bAcc
      evalH0Slice useRed rem (Nat.add a 1) was (Nat.add acc (Nat.mul wa (goB a (wa :: was) 0)))

def evalH0Range (useRed : Bool) (start count : Nat) : Nat :=
  evalH0Slice useRed count start (W_macro_list.drop start) 0

def evalQuadComm (useRed : Bool) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (c, wc) :: rest, acc =>
    match mask4C useRed c with
    | (mc0, mc1, mc2, mc3) =>
      let gtSum := sumMaskW mc0 mc1 mc2 mc3 rest 0
      let diagTerm := if Nat.beq (getBit4 mc0 mc1 mc2 mc3 c) 1 then wc else 0
      evalQuadComm useRed rest (Nat.add acc (Nat.mul wc (Nat.add diagTerm (Nat.mul 2 gtSum))))

def evalQuadMacro (useRed : Bool) (a b : Nat) : Nat :=
  match mask4C useRed a, mask4C useRed b with
  | (ma0, ma1, ma2, ma3), (mb0, mb1, mb2, mb3) =>
    let comm := buildComm ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 0 W_macro_list
    evalQuadComm useRed comm 0

def evalHK2Range (useRed : Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, e, acc =>
    match edgeEnds e with
    | (a, b) =>
      evalHK2Range useRed k (Nat.add e 1)
        (Nat.add acc (Nat.mul (Nat.mul 2 (s1_edge e)) (evalQuadMacro useRed a b)))

def evalH2K2 (useRed : Bool) : Nat :=
  let rec sumNb (ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 c : Nat) : List Nat → Nat → Nat
    | [], acc => acc
    | e2 :: es, acc =>
      if Nat.beq (getBit4 ma0 ma1 ma2 ma3 e2) 1 && Nat.beq (getBit4 mb0 mb1 mb2 mb3 e2) 1 then
        sumNb ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 c es (Nat.add acc (s1Dir c e2))
      else sumNb ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 c es acc
  let rec goE : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let e := Nat.sub 1247 k
      match edgeEnds e with
      | (a, b) =>
        match mask4C useRed a, mask4C useRed b with
        | (ma0, ma1, ma2, ma3), (mb0, mb1, mb2, mb3) =>
          let rec goC : Nat → Nat → Nat
            | 0, cAcc => cAcc
            | kc + 1, cAcc =>
              let c := Nat.sub 191 kc
              if Nat.beq (getBit4 ma0 ma1 ma2 ma3 c) 1 && Nat.beq (getBit4 mb0 mb1 mb2 mb3 c) 1 then
                goC kc (Nat.add cAcc (sumNb ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 c (nb_list c) 0))
              else goC kc cAcc
          goE k (Nat.add acc (Nat.mul (Nat.mul 2 (s1_edge e)) (goC 192 0)))
  goE 1248 0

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

def evalHP3 (useRed : Bool) : Nat :=
  let rec goA1 : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let a1 := Nat.sub 191 k
      forceListHead (W_q a1) (fun wa1 =>
        let nbs := nb_list a1
        let rec go0 : List Nat → Nat → Nat
          | [], a0Acc => a0Acc
          | a0 :: xs0, a0Acc =>
            forceListHead (fwDirLocal a1 a0) (fun fw0 =>
              match mask4C useRed a0 with
              | (m0, m1, m2, m3) =>
                let diagTerm :=
                  if Nat.beq (getBit4 m0 m1 m2 m3 a0) 1 then
                    Nat.mul (wDotList wa1 fw0 fw0) (countCommon3 useRed a0 a1 a0)
                  else 0
                let rec go2 : List Nat → Nat → Nat
                  | [], a2Acc => a2Acc
                  | a2 :: xs2, a2Acc =>
                    if Nat.beq (getBit4 m0 m1 m2 m3 a2) 1 then
                      let sp3 := wDotList wa1 fw0 (fwDirLocal a1 a2)
                      go2 xs2 (Nat.add a2Acc (Nat.mul (Nat.mul 2 sp3) (countCommon3 useRed a0 a1 a2)))
                    else go2 xs2 a2Acc
                go0 xs0 (Nat.add (Nat.add a0Acc diagTerm) (go2 xs0 0)))
        goA1 k (Nat.add acc (go0 nbs 0)))
  goA1 192 0

def sumFwMasked (m10 m11 m12 m13 m20 m21 m22 m23 : Nat) : List (Nat × List Nat) → List Nat → List Nat
  | [], acc => acc
  | (a3, fw3) :: xs, acc =>
    if Nat.beq (getBit4 m10 m11 m12 m13 a3) 1 && Nat.beq (getBit4 m20 m21 m22 m23 a3) 1 then
      sumFwMasked m10 m11 m12 m13 m20 m21 m22 m23 xs (vecAdd acc fw3)
    else sumFwMasked m10 m11 m12 m13 m20 m21 m22 m23 xs acc

def zero40 : List Nat := List.replicate 40 0

def evalHK13 (useRed : Bool) : Nat :=
  let rec goA0 : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let a0 := Nat.sub 191 k
      forceListHead (W_q a0) (fun wa0 =>
        let fwNbs := (nb_list a0).map (fun x => (x, fwDirLocal a0 x))
        let rec go1 : List (Nat × List Nat) → Nat → Nat
          | [], a1Acc => a1Acc
          | (a1, fw1) :: xs1, a1Acc =>
            match mask4C useRed a1 with
            | (m10, m11, m12, m13) =>
              forceNatList (vecMul wa0 fw1) (fun w1 =>
                let rec go2 : List (Nat × List Nat) → Nat → Nat
                  | [], a2Acc => a2Acc
                  | (a2, fw2) :: xs2, a2Acc =>
                    if Nat.beq (getBit4 m10 m11 m12 m13 a2) 1 then
                      match mask4C useRed a2 with
                      | (m20, m21, m22, m23) =>
                        let acc3 := sumFwMasked m10 m11 m12 m13 m20 m21 m22 m23 fwNbs zero40
                        go2 xs2 (Nat.add a2Acc (wDotList w1 fw2 acc3))
                    else go2 xs2 a2Acc
                go1 xs1 (Nat.add a1Acc (go2 fwNbs 0)))
        goA0 k (Nat.add acc (go1 fwNbs 0)))
  goA0 192 0


def sumQ30 (useRed : Bool) (uP : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (c, wc) :: rest, acc =>
    let d := Nat.mod (Nat.div (Nat.mul (cRow30 useRed c) uP) S191_30) B30
    forceNat (Nat.add acc (Nat.mul wc d)) (fun acc' => sumQ30 useRed uP rest acc')

def finishH0Pair (useRed : Bool) (a b wb bSelfW p2b : Nat) (xs : List (Nat × Nat)) (wGt uP : Nat) : Nat :=
  forceNat uP (fun uP' =>
  forceNat wGt (fun wGt' =>
    let qGt := sumQ30 useRed uP' xs 0
    let cbb := Nat.beq (Nat.mod (Nat.div bSelfW p2b) 2) 1
    if Nat.beq a b then
      let diagPart := if cbb then Nat.mul wb (Nat.add wb (Nat.mul 4 wGt')) else 0
      Nat.add diagPart (Nat.mul 6 qGt)
    else
      let diagPart := if cbb then Nat.mul wb (Nat.add (Nat.mul 4 wb) (Nat.mul 12 wGt')) else 0
      Nat.add diagPart (Nat.mul 12 qGt)))

def walkH0BucketB (useRed : Bool) (a wordIdx : Nat) (s1 s2 s3 : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (b, p2b, wb, _) :: rest, acc =>
    match mask4C useRed b with
    | (mb0, mb1, mb2, mb3) =>
      let term :=
        if Nat.beq wordIdx 0 then
          collectOne30C mb3 s3 [] 0 0 (fun x3 w3 u3 =>
          collectOne30C mb2 s2 x3 w3 u3 (fun x2 w2 u2 =>
          collectOne30C mb1 s1 x2 w2 u2 (fun x1 w1 u1 =>
          collectOne30C mb0 rest x1 w1 u1 (finishH0Pair useRed a b wb mb0 p2b))))
        else if Nat.beq wordIdx 1 then
          collectOne30C mb3 s3 [] 0 0 (fun x3 w3 u3 =>
          collectOne30C mb2 s2 x3 w3 u3 (fun x2 w2 u2 =>
          collectOne30C mb1 rest x2 w2 u2 (finishH0Pair useRed a b wb mb1 p2b)))
        else if Nat.beq wordIdx 2 then
          collectOne30C mb3 s3 [] 0 0 (fun x3 w3 u3 =>
          collectOne30C mb2 rest x3 w3 u3 (finishH0Pair useRed a b wb mb2 p2b))
        else
          collectOne30C mb3 rest [] 0 0 (finishH0Pair useRed a b wb mb3 p2b)
      forceNat (Nat.add acc (Nat.mul wb term)) (fun acc' =>
        walkH0BucketB useRed a wordIdx s1 s2 s3 rest acc')

def evalH0OneAK (useRed : Bool) (a wa : Nat) : Nat :=
  match mask4C useRed a with
  | (ma0, ma1, ma2, ma3) =>
    let bSum :=
      if Nat.ble a 47 then
        forceQuads (filterOne30 ma0 (wm30_0.drop a)) (fun s0 =>
        forceQuads (filterOne30 ma1 wm30_1) (fun s1 =>
        forceQuads (filterOne30 ma2 wm30_2) (fun s2 =>
        forceQuads (filterOne30 ma3 wm30_3) (fun s3 =>
          let t0 := walkH0BucketB useRed a 0 s1 s2 s3 s0 0
          let t1 := walkH0BucketB useRed a 1 [] s2 s3 s1 t0
          let t2 := walkH0BucketB useRed a 2 [] [] s3 s2 t1
          walkH0BucketB useRed a 3 [] [] [] s3 t2))))
      else if Nat.ble a 95 then
        forceQuads (filterOne30 ma1 (wm30_1.drop (Nat.sub a 48))) (fun s1 =>
        forceQuads (filterOne30 ma2 wm30_2) (fun s2 =>
        forceQuads (filterOne30 ma3 wm30_3) (fun s3 =>
          let t1 := walkH0BucketB useRed a 1 [] s2 s3 s1 0
          let t2 := walkH0BucketB useRed a 2 [] [] s3 s2 t1
          walkH0BucketB useRed a 3 [] [] [] s3 t2)))
      else if Nat.ble a 143 then
        forceQuads (filterOne30 ma2 (wm30_2.drop (Nat.sub a 96))) (fun s2 =>
        forceQuads (filterOne30 ma3 wm30_3) (fun s3 =>
          let t2 := walkH0BucketB useRed a 2 [] [] s3 s2 0
          walkH0BucketB useRed a 3 [] [] [] s3 t2))
      else
        forceQuads (filterOne30 ma3 (wm30_3.drop (Nat.sub a 144))) (fun s3 =>
          walkH0BucketB useRed a 3 [] [] [] s3 0)
    Nat.mul wa bSum

def evalH0SliceK (useRed : Bool) : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | rem + 1, a, wa :: was, acc =>
    forceNat (Nat.add acc (evalH0OneAK useRed a wa)) (fun acc' =>
      evalH0SliceK useRed rem (Nat.add a 1) was acc')

def evalH0RangeK (useRed : Bool) (start count : Nat) : Nat :=
  evalH0SliceK useRed count start (W_macro_list.drop start) 0

def evalHK2OneA (useRed : Bool) (a : Nat) : Nat :=
  match mask4C useRed a with
  | (ma0, ma1, ma2, ma3) =>
    forceQuads (filterOne30 ma0 wm30_0) (fun s0 =>
    forceQuads (filterOne30 ma1 wm30_1) (fun s1 =>
    forceQuads (filterOne30 ma2 wm30_2) (fun s2 =>
    forceQuads (filterOne30 ma3 wm30_3) (fun s3 =>
      let rec goNb : List Nat → Nat → Nat
        | [], bAcc => bAcc
        | b :: bs, bAcc =>
          if Nat.ble (Nat.add a 1) b then
            match mask4C useRed b with
            | (mb0, mb1, mb2, mb3) =>
              let qv :=
                collectOne30C mb3 s3 [] 0 0 (fun x3 _ u3 =>
                collectOne30C mb2 s2 x3 0 u3 (fun x2 _ u2 =>
                collectOne30C mb1 s1 x2 0 u2 (fun x1 _ u1 =>
                collectOne30C mb0 s0 x1 0 u1 (fun xs _ uP => forceNat uP (fun uP' => sumQ30 useRed uP' xs 0)))))
              forceNat (Nat.add bAcc (Nat.mul (Nat.mul 2 (s1_edge (edgeId a b))) qv)) (fun bAcc' => goNb bs bAcc')
          else goNb bs bAcc
      goNb (nb_list a) 0))))

def evalHK2RangeA (useRed : Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, a, acc =>
    forceNat (Nat.add acc (evalHK2OneA useRed a)) (fun acc' => evalHK2RangeA useRed rem (Nat.add a 1) acc')

def sumS1_71 (uP : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | c :: rest, acc =>
    let d := Nat.mod (Nat.div (Nat.mul (s1Row71 c) uP) S191_71) B71
    forceNat (Nat.add acc d) (fun acc' => sumS1_71 uP rest acc')

def evalH2K2OneA (useRed : Bool) (a : Nat) : Nat :=
  match mask4C useRed a with
  | (ma0, ma1, ma2, ma3) =>
    forceTriples (filterOne71 ma0 wm71_0) (fun s0 =>
    forceTriples (filterOne71 ma1 wm71_1) (fun s1 =>
    forceTriples (filterOne71 ma2 wm71_2) (fun s2 =>
    forceTriples (filterOne71 ma3 wm71_3) (fun s3 =>
      let rec goNb : List Nat → Nat → Nat
        | [], bAcc => bAcc
        | b :: bs, bAcc =>
          if Nat.ble (Nat.add a 1) b then
            match mask4C useRed b with
            | (mb0, mb1, mb2, mb3) =>
              let qv :=
                collectOne71C mb3 s3 [] 0 (fun x3 u3 =>
                collectOne71C mb2 s2 x3 u3 (fun x2 u2 =>
                collectOne71C mb1 s1 x2 u2 (fun x1 u1 =>
                collectOne71C mb0 s0 x1 u1 (fun xs uP => forceNat uP (fun uP' => sumS1_71 uP' xs 0)))))
              forceNat (Nat.add bAcc (Nat.mul (Nat.mul 2 (s1_edge (edgeId a b))) qv)) (fun bAcc' => goNb bs bAcc')
          else goNb bs bAcc
      goNb (nb_list a) 0))))

def evalH2K2RangeA (useRed : Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, a, acc =>
    forceNat (Nat.add acc (evalH2K2OneA useRed a)) (fun acc' => evalH2K2RangeA useRed rem (Nat.add a 1) acc')

def evalHP3OneA1 (useRed : Bool) (a1 : Nat) : Nat :=
  forceNatList (W_q a1) (fun wa1 =>
  forceFwList ((nb_list a1).map (fun x => (x, fwDirLocal a1 x))) (fun fwNbs =>
    match mask4C useRed a1 with
    | (m10, m11, m12, m13) =>
      forceQuads (filterOne30 m10 wm30_0) (fun s0 =>
      forceQuads (filterOne30 m11 wm30_1) (fun s1 =>
      forceQuads (filterOne30 m12 wm30_2) (fun s2 =>
      forceQuads (filterOne30 m13 wm30_3) (fun s3 =>
        let rec go0 : List (Nat × List Nat) → Nat → Nat
          | [], a0Acc => a0Acc
          | (a0, fw0) :: xs0, a0Acc =>
            match mask4C useRed a0 with
            | (m0, m1, m2, m3) =>
              forceNat (sumWP30 m0 s0 (sumWP30 m1 s1 (sumWP30 m2 s2 (sumWP30 m3 s3 0)))) (fun uP' =>
                let diagTerm :=
                  if Nat.beq (getBit4F m0 m1 m2 m3 a0) 1 then
                    Nat.mul (wDotList wa1 fw0 fw0) (Nat.mod (Nat.div (Nat.mul (cRow30 useRed a0) uP') S191_30) B30)
                  else 0
                let rec go2 : List (Nat × List Nat) → Nat → Nat
                  | [], a2Acc => a2Acc
                  | (a2, fw2) :: xs2, a2Acc =>
                    if Nat.beq (getBit4F m0 m1 m2 m3 a2) 1 then
                      let sp3 := wDotList wa1 fw0 fw2
                      let cnt := Nat.mod (Nat.div (Nat.mul (cRow30 useRed a2) uP') S191_30) B30
                      forceNat (Nat.add a2Acc (Nat.mul (Nat.mul 2 sp3) cnt)) (fun a2Acc' => go2 xs2 a2Acc')
                    else go2 xs2 a2Acc
                forceNat (Nat.add (Nat.add a0Acc diagTerm) (go2 xs0 0)) (fun nAcc => go0 xs0 nAcc))
        go0 fwNbs 0))))))

def evalHP3RangeA1 (useRed : Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, a1, acc =>
    forceNat (Nat.add acc (evalHP3OneA1 useRed a1)) (fun acc' => evalHP3RangeA1 useRed rem (Nat.add a1 1) acc')

def forceFwSpine {α : Type} : List (Nat × List Nat) → (List (Nat × List Nat) → α) → α
  | [], k => k []
  | p :: xs, k => forceFwSpine xs (fun xs' => k (p :: xs'))

def filterFwBit4F (m0 m1 m2 m3 : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (a, fw) :: xs =>
    if Nat.beq (getBit4F m0 m1 m2 m3 a) 1 then
      (a, fw) :: filterFwBit4F m0 m1 m2 m3 xs
    else filterFwBit4F m0 m1 m2 m3 xs

def sumFwMasked1F (m20 m21 m22 m23 : Nat) : List (Nat × List Nat) → List Nat → List Nat
  | [], acc => acc
  | (a3, fw3) :: xs, acc =>
    if Nat.beq (getBit4F m20 m21 m22 m23 a3) 1 then
      sumFwMasked1F m20 m21 m22 m23 xs (vecAdd acc fw3)
    else sumFwMasked1F m20 m21 m22 m23 xs acc

def evalHK13Go2 (useRed : Bool) (w1 : List Nat) (fw1Nbs : List (Nat × List Nat)) :
    List (Nat × List Nat) → Nat → Nat
  | [], a2Acc => a2Acc
  | (a2, fw2) :: xs2, a2Acc =>
    match mask4C useRed a2 with
    | (m20, m21, m22, m23) =>
      let acc3 := sumFwMasked1F m20 m21 m22 m23 fw1Nbs zero40A
      forceNat (Nat.add a2Acc (wDotList w1 fw2 acc3)) (fun a2Acc' =>
        evalHK13Go2 useRed w1 fw1Nbs xs2 a2Acc')

def evalHK13OneA0 (useRed : Bool) (a0 : Nat) : Nat :=
  forceNatList (W_q a0) (fun wa0 =>
  forceFwList ((nb_list a0).map (fun x => (x, fwDirLocal a0 x))) (fun fwNbs =>
    let rec go1 : List (Nat × List Nat) → Nat → Nat
      | [], a1Acc => a1Acc
      | (a1, fw1) :: xs1, a1Acc =>
        match mask4C useRed a1 with
        | (m10, m11, m12, m13) =>
          forceNatList (vecMul wa0 fw1) (fun w1 =>
          forceFwSpine (filterFwBit4F m10 m11 m12 m13 fwNbs) (fun fw1Nbs =>
            forceNat (Nat.add a1Acc (evalHK13Go2 useRed w1 fw1Nbs fw1Nbs 0)) (fun nAcc => go1 xs1 nAcc)))
    go1 fwNbs 0))

def evalHK13RangeA0 (useRed : Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, a0, acc =>
    forceNat (Nat.add acc (evalHK13OneA0 useRed a0)) (fun acc' => evalHK13RangeA0 useRed rem (Nat.add a0 1) acc')

theorem forceNat_id {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

theorem forceFwSpine_id {α : Type} (xs : List (Nat × List Nat)) (k : List (Nat × List Nat) → α) :
    forceFwSpine xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons p xs ih => exact ih (fun xs' => k (p :: xs'))

private theorem nat_add_eq_plus (a b : Nat) : Nat.add a b = a + b := rfl

theorem evalHK13RangeA0_acc_core (useRed : Bool) :
    ∀ n a acc, evalHK13RangeA0 useRed n a acc = acc + evalHK13RangeA0 useRed n a 0
  | 0, _, acc => by simp [evalHK13RangeA0]
  | n + 1, a, acc => by
    simp only [evalHK13RangeA0, forceNat_id, nat_add_eq_plus, Nat.zero_add]
    rw [evalHK13RangeA0_acc_core useRed n (a + 1) (acc + evalHK13OneA0 useRed a),
        evalHK13RangeA0_acc_core useRed n (a + 1) (evalHK13OneA0 useRed a),
        Nat.add_assoc]

theorem evalHK13RangeA0_add_core (useRed : Bool) :
    ∀ n1 n2 a acc,
      evalHK13RangeA0 useRed (n1 + n2) a acc =
        evalHK13RangeA0 useRed n2 (a + n1) (evalHK13RangeA0 useRed n1 a acc)
  | 0, n2, a, acc => by simp [evalHK13RangeA0]
  | n1 + 1, n2, a, acc => by
    rw [Nat.succ_add]
    simp only [evalHK13RangeA0, forceNat_id, nat_add_eq_plus]
    rw [evalHK13RangeA0_add_core useRed n1 n2 (a + 1) (acc + evalHK13OneA0 useRed a),
        Nat.add_assoc, Nat.add_comm 1 n1]

theorem evalHK13RangeA0_split (useRed : Bool) (n1 n2 a v1 v2 v : Nat)
    (h1 : evalHK13RangeA0 useRed n1 a 0 = v1)
    (h2 : evalHK13RangeA0 useRed n2 (a + n1) 0 = v2)
    (hsum : v1 + v2 = v) :
    evalHK13RangeA0 useRed (n1 + n2) a 0 = v := by
  rw [evalHK13RangeA0_add_core, h1, evalHK13RangeA0_acc_core, h2, hsum]

end RamseyK4Certs.Eval.LowerMacro
