module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock06
public import RamseyK4Certs.WitnessData.PackFwd06
public import RamseyK4Certs.WitnessData.PackRev06
public import RamseyK4Certs.WitnessData.PackK4_06
import RamseyK4Certs.WitnessData.BlockCert14

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert06
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock06.get e)
      (PackFwd06.getPA e) (PackRev06.getPA e)
      (PackFwd06.getPC e) (PackRev06.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock06.get e) (PackK4_06.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock06.get e) (PackK4_06.getSpW e) && certSpWList es

def ceEdges : List Nat := [469, 480, 491, 502, 513, 524, 535]
def spwEdges : List Nat := [468, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545]

public theorem cert_blocks_06_a : certRange 39 468 = true := by decide +kernel
public theorem cert_blocks_06_b : certRange 39 507 = true := by decide +kernel
public theorem cert_fce_06 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_06 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert06
