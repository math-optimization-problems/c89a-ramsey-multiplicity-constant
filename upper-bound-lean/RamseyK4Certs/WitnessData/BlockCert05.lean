module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock05
public import RamseyK4Certs.WitnessData.PackFwd05
public import RamseyK4Certs.WitnessData.PackRev05
public import RamseyK4Certs.WitnessData.PackK4_05
import RamseyK4Certs.FastKernelAccel

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert05
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock05.get e)
      (PackFwd05.getPA e) (PackRev05.getPA e)
      (PackFwd05.getPC e) (PackRev05.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock05.get e) (PackK4_05.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock05.get e) (PackK4_05.getSpW e) && certSpWList es

def ceEdges : List Nat := [458]
def spwEdges : List Nat := [390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 459, 460, 461, 462, 463, 464, 465, 466, 467]

public theorem cert_blocks_05_a : certRange 39 390 = true := by decide +kernel
public theorem cert_blocks_05_b : certRange 39 429 = true := by decide +kernel
public theorem cert_fce_05 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_05 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert05
