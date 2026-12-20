module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock15
public import RamseyK4Certs.WitnessData.PackFwd15
public import RamseyK4Certs.WitnessData.PackRev15
public import RamseyK4Certs.WitnessData.PackK4_15
import RamseyK4Certs.WitnessData.PackK4_01

@[expose] public section

namespace RamseyK4Certs.WitnessData.BlockCert15
open RamseyK4Certs RamseyK4Certs.WitnessData

def certOne (e : Nat) : Bool :=
  match edgeEnds e with
  | (a, b) =>
    certBlockFull (W_q a) (W_q b) (SpBlock15.get e)
      (PackFwd15.getPA e) (PackRev15.getPA e)
      (PackFwd15.getPC e) (PackRev15.getPC e)
      (FWData1.getFwd e) (FWData1.getRev e)

def certRange : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, e => certOne e && certRange k (Nat.add e 1)

def certFceList : List Nat → Bool
  | [] => true
  | e :: es => checkFce96 (SpBlock15.get e) (PackK4_15.getFce96 e) && certFceList es

def certSpWList : List Nat → Bool
  | [] => true
  | e :: es =>
    match edgeEnds e with
    | (_, b) => checkSpWMat (W_q b) (SpBlock15.get e) (PackK4_15.getSpW e) && certSpWList es

def ceEdges : List Nat := [1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247]
def spwEdges : List Nat := []

public theorem cert_blocks_15_a : certRange 39 1170 = true := by decide +kernel
public theorem cert_blocks_15_b : certRange 39 1209 = true := by decide +kernel
public theorem cert_fce_15 : certFceList ceEdges = true := by decide +kernel
public theorem cert_spw_15 : certSpWList spwEdges = true := by decide +kernel

end RamseyK4Certs.WitnessData.BlockCert15
