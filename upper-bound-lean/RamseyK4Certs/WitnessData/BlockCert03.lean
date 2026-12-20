module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock03
public import RamseyK4Certs.WitnessData.PackFwd03
public import RamseyK4Certs.WitnessData.PackRev03
public import RamseyK4Certs.WitnessData.PackK4_03
import RamseyK4Certs.WitnessData.BlockCert07

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert03
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock03.get e)
      (PackFwd03.getPA e) (PackRev03.getPA e)
      (PackFwd03.getPC e) (PackRev03.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock03.get e) (PackK4_03.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock03.get e) (PackK4_03.getSpW e) && certSpWList es

def ceEdges : List Nat := []
def spwEdges : List Nat := [234, 245, 246, 257, 258, 269, 270, 281, 282, 293, 294, 305, 306]

public theorem cert_blocks_03_a : certRange 39 234 = true := by decide +kernel
public theorem cert_blocks_03_b : certRange 39 273 = true := by decide +kernel
public theorem cert_fce_03 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_03 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert03
