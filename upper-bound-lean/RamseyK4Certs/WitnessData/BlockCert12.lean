module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock12
public import RamseyK4Certs.WitnessData.PackFwd12
public import RamseyK4Certs.WitnessData.PackRev12
public import RamseyK4Certs.WitnessData.PackK4_12
import RamseyK4Certs.WitnessData.BlockCert05

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert12
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock12.get e)
      (PackFwd12.getPA e) (PackRev12.getPA e)
      (PackFwd12.getPC e) (PackRev12.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock12.get e) (PackK4_12.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock12.get e) (PackK4_12.getSpW e) && certSpWList es

def ceEdges : List Nat := [942, 951, 960, 969, 978, 983, 984, 985, 986, 987]
def spwEdges : List Nat := [988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013]

public theorem cert_blocks_12_a : certRange 39 936 = true := by decide +kernel
public theorem cert_blocks_12_b : certRange 39 975 = true := by decide +kernel
public theorem cert_fce_12 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_12 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert12
