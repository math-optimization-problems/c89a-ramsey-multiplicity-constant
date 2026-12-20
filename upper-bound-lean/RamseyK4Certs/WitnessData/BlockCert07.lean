module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.SpBlock07
public import RamseyK4Certs.WitnessData.PackFwd07
public import RamseyK4Certs.WitnessData.PackRev07
public import RamseyK4Certs.WitnessData.PackK4_07
import RamseyK4Certs.WitnessData.BlockCert15

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert07
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock07.get e)
      (PackFwd07.getPA e) (PackRev07.getPA e)
      (PackFwd07.getPC e) (PackRev07.getPC e)
      (FWData0.getFwd e) (FWData0.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock07.get e) (PackK4_07.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock07.get e) (PackK4_07.getSpW e) && certSpWList es

def ceEdges : List Nat := [546, 557, 568, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623]
def spwEdges : List Nat := [547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578]

public theorem cert_blocks_07_a : certRange 39 546 = true := by decide +kernel
public theorem cert_blocks_07_b : certRange 39 585 = true := by decide +kernel
public theorem cert_fce_07 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_07 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert07
