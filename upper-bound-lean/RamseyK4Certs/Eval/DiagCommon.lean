module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.FastKernelAccel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.DataDispatch
public import RamseyK4Certs.WitnessData.MacroAccelDataR
import RamseyK4Certs.WitnessData.BlockCert00

@[expose] public section

namespace RamseyK4Certs.Eval.DiagCommon
open RamseyK4Certs RamseyK4Certs.Accel RamseyK4Certs.WitnessData
open RamseyK4Certs.WitnessData.MacroAccelDataR

def buildDiagMasks (nbs : List Nat) : (List Nat × List Nat) :=
  let rec go : Nat → List Nat → (List Nat × List Nat)
    | _, [] => ([], [])
    | i, b1 :: rest =>
      match mask4B b1 with
      | (m0, m1, m2, m3) =>
        let dMask := if Nat.beq (getBit4 m0 m1 m2 m3 b1) 1 then Nat.shiftLeft 1 i else 0
        let rec offGo : Nat → List Nat → Nat → Nat
          | _, [], m => m
          | j, b2 :: bs2, m =>
            let ok := (!Nat.beq i j) && Nat.beq (getBit4 m0 m1 m2 m3 b2) 1
            offGo (Nat.add j 1) bs2 (if ok then Nat.add m (Nat.shiftLeft 1 j) else m)
        let oMask := offGo 0 nbs 0
        match go (Nat.add i 1) rest with
        | (ds, os) => (dMask :: ds, oMask :: os)
  go 0 nbs

def evalDiagNodeById (a : Nat) : Nat :=
  if Nat.beq (C_blue a a) 0 then 0
  else
    let nbs := nb_list a
    let pAs := nbs.map (fun b => pADir a b)
    let pCs := nbs.map (fun b => pCDir b a)
    match buildDiagMasks nbs with
    | (dM, oM) => evalDiagNodePre (W_q a) pAs pCs dM oM

def evalDiagList : List Nat → Nat → Nat
  | [], acc => acc
  | a :: as_, acc => evalDiagList as_ (Nat.add acc (evalDiagNodeById a))

def evalDiagNodeInl (a : Nat) : Nat :=
  match diagOrder a with
  | [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] =>
    forceNatList (W_q a) (fun wa =>
    match splitN 20 wa with
    | (wL, wH) =>
      match splitN 10 wL, splitN 10 wH with
      | (w0, w1), (w2, w3) =>
        forcePair (group20_40 (pCDir n0 a)) (fun a0 b0 =>
        forcePair (group20_40 (pCDir n1 a)) (fun a1 b1 =>
        forcePair (group20_40 (pCDir n2 a)) (fun a2 b2 =>
        forcePair (group20_40 (pCDir n3 a)) (fun a3 b3 =>
        forcePair (group20_40 (pCDir n4 a)) (fun a4 b4 =>
        forcePair (group20_40 (pCDir n5 a)) (fun a5 b5 =>
        forcePair (group20_40 (pCDir n6 a)) (fun a6 b6 =>
        forcePair (group20_40 (pCDir n7 a)) (fun a7 b7 =>
        forcePair (group20_40 (pCDir n8 a)) (fun a8 b8 =>
        forcePair (group20_40 (pCDir n9 a)) (fun a9 b9 =>
        forcePair (group20_40 (pCDir n10 a)) (fun a10 b10 =>
        forcePair (group20_40 (pCDir n11 a)) (fun a11 b11 =>
        forcePair (group20_40 (pCDir n12 a)) (fun a12 b12 =>
          diagRowsInl w0 w1 w2 w3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
            wa 0 (pADir a n0) (pADir a n1) (pADir a n2) (pADir a n3) (pADir a n4) (pADir a n5)
            (pADir a n6) (pADir a n7) (pADir a n8) (pADir a n9) (pADir a n10) (pADir a n11) (pADir a n12) 0))))))))))))))
  | _ => 0

def evalDiagListInl : List Nat → Nat → Nat
  | [], acc => acc
  | a :: as_, acc => forceNat (Nat.add acc (evalDiagNodeInl a)) (fun acc' => evalDiagListInl as_ acc')

end RamseyK4Certs.Eval.DiagCommon
