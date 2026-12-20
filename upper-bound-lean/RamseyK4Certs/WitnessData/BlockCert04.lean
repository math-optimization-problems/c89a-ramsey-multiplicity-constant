module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock04
public import RamseyK4Certs.WitnessData.PackFwd04
public import RamseyK4Certs.WitnessData.PackRev04
public import RamseyK4Certs.WitnessData.PackK4_04
import RamseyK4Certs.WitnessData.BlockCert13

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert04
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock04.get e)
      (PackFwd04.getPA e) (PackRev04.getPA e)
      (PackFwd04.getPC e) (PackRev04.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock04.get e) (PackK4_04.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock04.get e) (PackK4_04.getSpW e) && certSpWList es

def ceEdges : List Nat := []
def spwEdges : List Nat := [317, 318, 329, 330, 341, 342, 353, 354, 365, 366, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389]

public theorem cert_blocks_04_a : certRange 39 312 = true := by decide +kernel
public theorem cert_blocks_04_b : certRange 39 351 = true := by decide +kernel
public theorem cert_fce_04 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_04 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert04
