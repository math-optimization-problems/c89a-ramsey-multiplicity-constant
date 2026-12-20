module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock00
public import RamseyK4Certs.WitnessData.PackFwd00
public import RamseyK4Certs.WitnessData.PackRev00
public import RamseyK4Certs.WitnessData.PackK4_00
import RamseyK4Certs.WitnessData.BlockCert10

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert00
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock00.get e)
      (PackFwd00.getPA e) (PackRev00.getPA e)
      (PackFwd00.getPC e) (PackRev00.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock00.get e) (PackK4_00.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock00.get e) (PackK4_00.getSpW e) && certSpWList es

def ceEdges : List Nat := []
def spwEdges : List Nat := []

public theorem cert_blocks_00_a : certRange 39 0 = true := by decide +kernel
public theorem cert_blocks_00_b : certRange 39 39 = true := by decide +kernel
public theorem cert_fce_00 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_00 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert00
