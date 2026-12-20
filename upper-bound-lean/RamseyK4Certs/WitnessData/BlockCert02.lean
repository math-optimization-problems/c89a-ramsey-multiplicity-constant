module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock02
public import RamseyK4Certs.WitnessData.PackFwd02
public import RamseyK4Certs.WitnessData.PackRev02
public import RamseyK4Certs.WitnessData.PackK4_02
import RamseyK4Certs.WitnessData.BlockCert03

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert02
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock02.get e)
      (PackFwd02.getPA e) (PackRev02.getPA e)
      (PackFwd02.getPC e) (PackRev02.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock02.get e) (PackK4_02.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock02.get e) (PackK4_02.getSpW e) && certSpWList es

def ceEdges : List Nat := []
def spwEdges : List Nat := []

public theorem cert_blocks_02_a : certRange 39 156 = true := by decide +kernel
public theorem cert_blocks_02_b : certRange 39 195 = true := by decide +kernel
public theorem cert_fce_02 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_02 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert02
