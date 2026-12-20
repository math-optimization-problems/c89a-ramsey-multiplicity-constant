module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock08
public import RamseyK4Certs.WitnessData.PackFwd08
public import RamseyK4Certs.WitnessData.PackRev08
public import RamseyK4Certs.WitnessData.PackK4_08
import RamseyK4Certs.WitnessData.BlockCert11

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert08
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock08.get e)
      (PackFwd08.getPA e) (PackRev08.getPA e)
      (PackFwd08.getPC e) (PackRev08.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock08.get e) (PackK4_08.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock08.get e) (PackK4_08.getSpW e) && certSpWList es

def ceEdges : List Nat := [624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 694, 695, 696, 697, 698, 699, 700, 701]
def spwEdges : List Nat := [640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 687, 688, 689, 690, 691, 692, 693]

public theorem cert_blocks_08_a : certRange 39 624 = true := by decide +kernel
public theorem cert_blocks_08_b : certRange 39 663 = true := by decide +kernel
public theorem cert_fce_08 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_08 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert08
