module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock14
public import RamseyK4Certs.WitnessData.PackFwd14
public import RamseyK4Certs.WitnessData.PackRev14
public import RamseyK4Certs.WitnessData.PackK4_14
import RamseyK4Certs.WitnessData.PackK4_02

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert14
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock14.get e)
      (PackFwd14.getPA e) (PackRev14.getPA e)
      (PackFwd14.getPC e) (PackRev14.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock14.get e) (PackK4_14.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock14.get e) (PackK4_14.getSpW e) && certSpWList es

def ceEdges : List Nat := [1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169]
def spwEdges : List Nat := [1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127]

public theorem cert_blocks_14_a : certRange 39 1092 = true := by decide +kernel
public theorem cert_blocks_14_b : certRange 39 1131 = true := by decide +kernel
public theorem cert_fce_14 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_14 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert14
