module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.MacroAccelDataB
public import RamseyK4Certs.WitnessData.MacroAccelDataR
public import RamseyK4Certs.WitnessData.MacroAccelDataS1
import RamseyK4Certs.WitnessData.BlockCert01

@[expose] public section

namespace RamseyK4Certs.Eval.LowerChecks
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData
open RamseyK4Certs.WitnessData.MacroAccelDataB
open RamseyK4Certs.WitnessData.MacroAccelDataR
open RamseyK4Certs.WitnessData.MacroAccelDataS1

def fwFwdLocal (e : Nat) : List Nat :=
  if Nat.ble e 623 then FWData0.getFwd e else FWData1.getFwd e

def fwRevLocal (e : Nat) : List Nat :=
  if Nat.ble e 623 then FWData0.getRev e else FWData1.getRev e

def fwDirLocal (a b : Nat) : List Nat :=
  if Nat.ble (Nat.add a 1) b then fwFwdLocal (edgeId a b) else fwRevLocal (edgeId b a)

def cRow30 (useRed : Bool) (c : Nat) : Nat :=
  if useRed then cRowR30 c else cRowB30 c

def checkWMList : Nat → List Nat → Bool
  | 192, [] => true
  | i, w :: ws => Nat.beq w (W_macro i) && checkWMList (Nat.add i 1) ws
  | _, _ => false

def checkMask4Row (a : Nat) (b0 b1 b2 b3 r0 r1 r2 r3 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let j := Nat.sub 191 k
    Nat.beq (getBit4 b0 b1 b2 b3 j) (C_blue a j) &&
    Nat.beq (getBit4 r0 r1 r2 r3 j) (C_redp a j) &&
    checkMask4Row a b0 b1 b2 b3 r0 r1 r2 r3 k

def checkMask4All : Nat → Bool
  | 0 => true
  | k + 1 =>
    let a := Nat.sub 191 k
    match mask4B a, mask4R a with
    | (b0, b1, b2, b3), (r0, r1, r2, r3) =>
      checkMask4Row a b0 b1 b2 b3 r0 r1 r2 r3 192 && checkMask4All k

def sumListNat : List Nat → Nat → Bool × Nat
  | [], acc => (true, acc)
  | x :: xs, acc =>
    match sumListNat xs (Nat.add acc x) with
    | (ok, s) => (ok && Nat.ble x 100000, s)

def checkWeights : Nat → Nat → Bool
  | 0, acc => Nat.beq acc W_TOT
  | k + 1, acc =>
    let a := Nat.sub 191 k
    let ws := W_q a
    match sumListNat ws 0 with
    | (okB, s) =>
      okB && Nat.beq ws.length 40 && Nat.beq s (W_macro a) && checkWeights k (Nat.add acc s)

def checkGraphSymm : Nat → Bool
  | 0 => true
  | k + 1 =>
    let a := Nat.sub 191 k
    let rec inner : Nat → Bool
      | 0 => true
      | j + 1 =>
        let b := Nat.sub 191 j
        Nat.beq (Cc_r a b) (Cc_r b a) &&
        (isFrac a b == isFrac b a) &&
        (if Nat.beq a b then (!isFrac a b) && Nat.beq (Cc_r a b) 0 else true) &&
        inner j
    inner 192 && checkGraphSymm k

def checkEdgeMap : Nat → Bool
  | 0 => true
  | k + 1 =>
    let e := Nat.sub 1247 k
    match edgeEnds e with
    | (a, b) =>
      Nat.ble (Nat.add a 1) b && Nat.ble (Nat.add b 1) 192 && isFrac a b &&
      Nat.beq (edgeId a b) e &&
      Nat.beq (s1_edge e) (dotList (W_q a) (fwFwdLocal e)) &&
      checkEdgeMap k

def checkNbList : Nat → Bool
  | 0 => true
  | k + 1 =>
    let a := Nat.sub 191 k
    let rec chk : Nat → List Nat → Bool
      | 0, [] => true
      | j + 1, xs =>
        let b := Nat.sub 191 j
        if isFrac a b then
          match xs with
          | y :: ys => Nat.beq y b && chk j ys
          | [] => false
        else chk j xs
      | _, _ => false
    chk 192 (nb_list a) && checkNbList k

def checkCoverValidF (useRed : Bool) : Bool :=
  let rec goA : Nat → Bool
    | 0 => true
    | ka + 1 =>
      let a := Nat.sub 191 ka
      match mask4C useRed a with
      | (ma0, ma1, ma2, ma3) =>
        let covA := if useRed then coverRedp_row a else coverBlue_row a
        let rec goB1 : List Nat → Bool
          | [] => true
          | b1 :: bs1 =>
            match mask4C useRed b1 with
            | (mb0, mb1, mb2, mb3) =>
              let covB1 := if useRed then coverRedp_row b1 else coverBlue_row b1
              let nb1 := nb_list b1
              let rec goB2 : List Nat → Bool
                | [] => true
                | b2 :: bs2 =>
                  if Nat.beq (getBit4F mb0 mb1 mb2 mb3 b2) 1 then
                    let c2 := Nat.beq (Nat.mod (Nat.div covB1 (pow2_192 b2)) 2) 1
                    let frB2 := isFrac_row b2
                    let rec goC : List Nat → Bool
                      | [] => true
                      | c :: cs =>
                        if Nat.ble (Nat.add a 1) c &&
                           Nat.beq (Nat.mod (Nat.div frB2 (pow2_192 c)) 2) 1 &&
                           Nat.beq (getBit4F ma0 ma1 ma2 ma3 c) 1 then
                          (Nat.beq (Nat.mod (Nat.div covA (pow2_192 c)) 2) 1 != c2) && goC cs
                        else goC cs
                    goC nb1 && goB2 bs2
                  else goB2 bs2
              goB2 bs1 && goB1 bs1
        goB1 (nb_list a) && goA ka
  goA 192

def checkWm30Bucket : Nat → Nat → Nat → List (Nat × Nat × Nat × Nat) → Bool
  | _, _, _, [] => true
  | idx, p2, p30, (i, q2, w, wp) :: rest =>
    Nat.beq i idx && Nat.beq q2 p2 && Nat.beq w (W_macro idx) &&
    Nat.beq wp (Nat.mul w p30) &&
    checkWm30Bucket (Nat.add idx 1) (Nat.mul p2 2) (Nat.mul p30 B30) rest

def checkWm71Bucket : Nat → Nat → Nat → List (Nat × Nat × Nat) → Bool
  | _, _, _, [] => true
  | idx, p2, p71, (i, q2, q71) :: rest =>
    Nat.beq i idx && Nat.beq q2 p2 && Nat.beq q71 p71 &&
    checkWm71Bucket (Nat.add idx 1) (Nat.mul p2 2) (Nat.mul p71 B71) rest

def checkWm30All : Bool :=
  Nat.beq wm30_0.length 48 && Nat.beq wm30_1.length 48 &&
  Nat.beq wm30_2.length 48 && Nat.beq wm30_3.length 48 &&
  checkWm30Bucket 0 1 1 wm30_0 &&
  checkWm30Bucket 48 1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 wm30_1 &&
  checkWm30Bucket 96 1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 wm30_2 &&
  checkWm30Bucket 144 1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 wm30_3

def checkWm71All : Bool :=
  Nat.beq wm71_0.length 48 && Nat.beq wm71_1.length 48 &&
  Nat.beq wm71_2.length 48 && Nat.beq wm71_3.length 48 &&
  checkWm71Bucket 0 1 1 wm71_0 &&
  checkWm71Bucket 48 1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 wm71_1 &&
  checkWm71Bucket 96 1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 wm71_2 &&
  checkWm71Bucket 144 1 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 wm71_3

def hornerC30 (m0 m1 m2 m3 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let e := Nat.sub 191 k
    hornerC30 m0 m1 m2 m3 k (Nat.add (Nat.mul acc B30) (getBit4F m0 m1 m2 m3 e))

def checkCRow30 (useRed : Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let c := Nat.sub 191 k
    match mask4C useRed c with
    | (m0, m1, m2, m3) =>
      Nat.beq (hornerC30 m0 m1 m2 m3 192 0) (cRow30 useRed c) && checkCRow30 useRed k

def hornerS1_71 (c : Nat) : Nat → List Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, nbs, acc =>
    let d := Nat.sub 191 k
    match nbs with
    | y :: ys =>
      if Nat.beq y d then
        hornerS1_71 c k ys (Nat.add (Nat.mul acc B71) (s1Dir c d))
      else
        hornerS1_71 c k (y :: ys) (Nat.mul acc B71)
    | [] => hornerS1_71 c k [] (Nat.mul acc B71)

def checkS1Row71 : Nat → Bool
  | 0 => true
  | k + 1 =>
    let c := Nat.sub 191 k
    Nat.beq (hornerS1_71 c 192 (nb_list c) 0) (s1Row71 c) && checkS1Row71 k

def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Nat.beq x y) && listNodup xs

def checkDiagMatrixRow (i xi : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, xj :: rest =>
    match mask4B xi with
    | (m0, m1, m2, m3) =>
      let exp :=
        if Nat.beq i j then 1
        else if (Nat.ble i 5 && Nat.ble 6 j && Nat.ble j 11 && !Nat.beq j (Nat.add i 6)) ||
                (Nat.ble 6 i && Nat.ble i 11 && Nat.ble j 5 && !Nat.beq i (Nat.add j 6)) then 1
        else 0
      Nat.beq (getBit4F m0 m1 m2 m3 xj) exp && checkDiagMatrixRow i xi (Nat.add j 1) rest

def checkDiagMatrix (ord : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, xi :: rest => checkDiagMatrixRow i xi 0 ord && checkDiagMatrix ord (Nat.add i 1) rest

def checkDiagOrders : Nat → Bool
  | 0 => true
  | k + 1 =>
    let a := Nat.sub 191 k
    let ord := diagOrder a
    let frA := isFrac_row a
    Nat.beq (C_blue a a) 1 &&
    Nat.beq ord.length 13 && Nat.beq (nb_list a).length 13 &&
    listNodup ord &&
    ord.all (fun x => Nat.ble (Nat.add x 1) 192 && Nat.beq (Nat.mod (Nat.div frA (pow2_192 x)) 2) 1) &&
    checkDiagMatrix ord 0 ord &&
    checkDiagOrders k

def checkEG12MatrixRow (i xi : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, xj :: rest =>
    match mask4B xi, mask4R xi with
    | (b0, b1, b2, b3), (r0, r1, r2, r3) =>
      let expB :=
        if Nat.beq i j then 1
        else if (Nat.ble i 5 && Nat.ble 6 j && !Nat.beq j (Nat.add i 6)) ||
                (Nat.ble 6 i && Nat.ble j 5 && !Nat.beq i (Nat.add j 6)) then 1
        else 0
      let expR := if Nat.beq i j then 0 else Nat.sub 1 expB
      Nat.beq (getBit4F b0 b1 b2 b3 xj) expB &&
      Nat.beq (getBit4F r0 r1 r2 r3 xj) expR &&
      checkEG12MatrixRow i xi (Nat.add j 1) rest

def checkEG12Matrix (ord : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, xi :: rest => checkEG12MatrixRow i xi 0 ord && checkEG12Matrix ord (Nat.add i 1) rest

def checkEG12One (e : Nat) (ord : List Nat) : Bool :=
  match edgeEnds e with
  | (a0, a2) =>
    let fr0 := isFrac_row a0
    let fr2 := isFrac_row a2
    let cn := (nb_list a0).filter (fun x => Nat.beq (Nat.mod (Nat.div fr2 (pow2_192 x)) 2) 1)
    Nat.ble (Nat.add e 1) 1248 &&
    Nat.beq ord.length 12 && Nat.beq cn.length 12 &&
    listNodup ord &&
    ord.all (fun x => Nat.ble (Nat.add x 1) 192 &&
                      Nat.beq (Nat.mod (Nat.div fr0 (pow2_192 x)) 2) 1 &&
                      Nat.beq (Nat.mod (Nat.div fr2 (pow2_192 x)) 2) 1) &&
    checkEG12Matrix ord 0 ord

def checkEG12OrdersList : List (Nat × List Nat) → Bool
  | [] => true
  | (e, ord) :: rest => checkEG12One e ord && checkEG12OrdersList rest

def checkNoPawBForEdge (a0 a2 : Nat) : List Nat → Bool
  | [] => true
  | a1 :: rest =>
    match mask4B a0, mask4B a2, mask4B a1 with
    | (x0, x1, x2, x3), (y0, y1, y2, y3), (z0, z1, z2, z3) =>
      let ok0 := (nb_list a0).all (fun a3 => !(Nat.beq (getBit4F y0 y1 y2 y3 a3) 1 && Nat.beq (getBit4F z0 z1 z2 z3 a3) 1))
      let ok2 := (nb_list a2).all (fun a3 => !(Nat.beq (getBit4F x0 x1 x2 x3 a3) 1 && Nat.beq (getBit4F z0 z1 z2 z3 a3) 1))
      ok0 && ok2 && checkNoPawBForEdge a0 a2 rest

def checkEG2Struct (cn : List Nat) : Bool :=
  match cn with
  | [n0, n1] =>
    match mask4B n0, mask4B n1, mask4R n0, mask4R n1 with
    | (b00, b01, b02, b03), (b10, b11, b12, b13), (r00, r01, r02, r03), (r10, r11, r12, r13) =>
      Nat.beq (getBit4F b00 b01 b02 b03 n0) 1 && Nat.beq (getBit4F b10 b11 b12 b13 n1) 1 &&
      Nat.beq (getBit4F b00 b01 b02 b03 n1) 0 && Nat.beq (getBit4F b10 b11 b12 b13 n0) 0 &&
      Nat.beq (getBit4F r00 r01 r02 r03 n0) 0 && Nat.beq (getBit4F r10 r11 r12 r13 n1) 0 &&
      Nat.beq (getBit4F r00 r01 r02 r03 n1) 1 && Nat.beq (getBit4F r10 r11 r12 r13 n0) 1
  | _ => true

def checkAllEGEdges : Nat → Bool
  | 0 => true
  | k + 1 =>
    let e := Nat.sub 1247 k
    match edgeEnds e with
    | (a0, a2) =>
      let fr2 := isFrac_row a2
      let cn := (nb_list a0).filter (fun x => Nat.beq (Nat.mod (Nat.div fr2 (pow2_192 x)) 2) 1)
      checkNoPawBForEdge a0 a2 cn && checkEG2Struct cn && checkAllEGEdges k

public theorem thm_checkWMList : checkWMList 0 W_macro_list = true := by decide +kernel
public theorem thm_checkMask4 : checkMask4All 192 = true := by decide +kernel
public theorem thm_checkWeights : checkWeights 192 0 = true := by decide +kernel
public theorem thm_checkGraphSymm : checkGraphSymm 192 = true := by decide +kernel
public theorem thm_checkEdgeMap : checkEdgeMap 1248 = true := by decide +kernel
public theorem thm_checkNbList : checkNbList 192 = true := by decide +kernel
public theorem thm_coverBlueValidF : checkCoverValidF false = true := by decide +kernel
public theorem thm_coverRedpValidF : checkCoverValidF true = true := by decide +kernel
public theorem thm_checkWm30 : checkWm30All = true := by decide +kernel
public theorem thm_checkWm71 : checkWm71All = true := by decide +kernel
public theorem thm_checkCRowB30 : checkCRow30 false 192 = true := by decide +kernel
public theorem thm_checkCRowR30 : checkCRow30 true 192 = true := by decide +kernel
public theorem thm_checkS1Row71 : checkS1Row71 192 = true := by decide +kernel
public theorem thm_checkDiagOrders : checkDiagOrders 192 = true := by decide +kernel
public theorem thm_checkEG12Orders : checkEG12OrdersList eg12OrderPairs = true := by decide +kernel
public theorem thm_checkAllEGEdges : checkAllEGEdges 1248 = true := by decide +kernel

end RamseyK4Certs.Eval.LowerChecks
