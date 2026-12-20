module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock01
public import RamseyK4Certs.WitnessData.PackFwd01
public import RamseyK4Certs.WitnessData.PackRev01
public import RamseyK4Certs.WitnessData.PackK4_01
import RamseyK4Certs.WitnessData.BlockCert09

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert01
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock01.get e)
      (PackFwd01.getPA e) (PackRev01.getPA e)
      (PackFwd01.getPC e) (PackRev01.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock01.get e) (PackK4_01.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock01.get e) (PackK4_01.getSpW e) && certSpWList es

def ceEdges : List Nat := []
def spwEdges : List Nat := []

public theorem cert_blocks_01_a : certRange 39 78 = true := by decide +kernel
public theorem cert_blocks_01_b : certRange 39 117 = true := by decide +kernel
public theorem cert_fce_01 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_01 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert01
