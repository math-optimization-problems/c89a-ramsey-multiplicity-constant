module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock10
public import RamseyK4Certs.WitnessData.PackFwd10
public import RamseyK4Certs.WitnessData.PackRev10
public import RamseyK4Certs.WitnessData.PackK4_10
import RamseyK4Certs.WitnessData.BlockCert12

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert10
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock10.get e)
      (PackFwd10.getPA e) (PackRev10.getPA e)
      (PackFwd10.getPC e) (PackRev10.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock10.get e) (PackK4_10.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock10.get e) (PackK4_10.getSpW e) && certSpWList es

def ceEdges : List Nat := [780, 789, 798, 807, 816, 825, 834, 843, 852]
def spwEdges : List Nat := []

public theorem cert_blocks_10_a : certRange 39 780 = true := by decide +kernel
public theorem cert_blocks_10_b : certRange 39 819 = true := by decide +kernel
public theorem cert_fce_10 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_10 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert10
