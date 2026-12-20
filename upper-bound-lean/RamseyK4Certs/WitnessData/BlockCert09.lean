module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock09
public import RamseyK4Certs.WitnessData.PackFwd09
public import RamseyK4Certs.WitnessData.PackRev09
public import RamseyK4Certs.WitnessData.PackK4_09
import RamseyK4Certs.WitnessData.BlockCert06

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert09
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock09.get e)
      (PackFwd09.getPA e) (PackRev09.getPA e)
      (PackFwd09.getPC e) (PackRev09.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock09.get e) (PackK4_09.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock09.get e) (PackK4_09.getSpW e) && certSpWList es

def ceEdges : List Nat := [702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 717, 726, 735, 744, 753, 762, 771]
def spwEdges : List Nat := []

public theorem cert_blocks_09_a : certRange 39 702 = true := by decide +kernel
public theorem cert_blocks_09_b : certRange 39 741 = true := by decide +kernel
public theorem cert_fce_09 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_09 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert09
