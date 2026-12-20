module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock11
public import RamseyK4Certs.WitnessData.PackFwd11
public import RamseyK4Certs.WitnessData.PackRev11
public import RamseyK4Certs.WitnessData.PackK4_11
import RamseyK4Certs.WitnessData.BlockCert04

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert11
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock11.get e)
      (PackFwd11.getPA e) (PackRev11.getPA e)
      (PackFwd11.getPC e) (PackRev11.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock11.get e) (PackK4_11.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock11.get e) (PackK4_11.getSpW e) && certSpWList es

def ceEdges : List Nat := [861, 870, 879, 888, 898, 907, 916, 925, 933]
def spwEdges : List Nat := []

public theorem cert_blocks_11_a : certRange 39 858 = true := by decide +kernel
public theorem cert_blocks_11_b : certRange 39 897 = true := by decide +kernel
public theorem cert_fce_11 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_11 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert11
