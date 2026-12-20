module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock13
public import RamseyK4Certs.WitnessData.PackFwd13
public import RamseyK4Certs.WitnessData.PackRev13
public import RamseyK4Certs.WitnessData.PackK4_13

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert13
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock13.get e)
      (PackFwd13.getPA e) (PackRev13.getPA e)
      (PackFwd13.getPC e) (PackRev13.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock13.get e) (PackK4_13.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock13.get e) (PackK4_13.getSpW e) && certSpWList es

def ceEdges : List Nat := []
def spwEdges : List Nat := [1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091]

public theorem cert_blocks_13_a : certRange 39 1014 = true := by decide +kernel
public theorem cert_blocks_13_b : certRange 39 1053 = true := by decide +kernel
public theorem cert_fce_13 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_13 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert13
