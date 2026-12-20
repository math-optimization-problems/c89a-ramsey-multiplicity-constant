module

public import RamseyK4Certs.FastKernel
public import RamseyK4Certs.WitnessData.MacroGraph
public import RamseyK4Certs.WitnessData.FWData0
public import RamseyK4Certs.WitnessData.FWData1
public import RamseyK4Certs.WitnessData.SpBlock00
public import RamseyK4Certs.WitnessData.PackFwd00
public import RamseyK4Certs.WitnessData.PackRev00
public import RamseyK4Certs.WitnessData.PackK4_00
public import RamseyK4Certs.WitnessData.SpBlock01
public import RamseyK4Certs.WitnessData.PackFwd01
public import RamseyK4Certs.WitnessData.PackRev01
public import RamseyK4Certs.WitnessData.PackK4_01
public import RamseyK4Certs.WitnessData.SpBlock02
public import RamseyK4Certs.WitnessData.PackFwd02
public import RamseyK4Certs.WitnessData.PackRev02
public import RamseyK4Certs.WitnessData.PackK4_02
public import RamseyK4Certs.WitnessData.SpBlock03
public import RamseyK4Certs.WitnessData.PackFwd03
public import RamseyK4Certs.WitnessData.PackRev03
public import RamseyK4Certs.WitnessData.PackK4_03
public import RamseyK4Certs.WitnessData.SpBlock04
public import RamseyK4Certs.WitnessData.PackFwd04
public import RamseyK4Certs.WitnessData.PackRev04
public import RamseyK4Certs.WitnessData.PackK4_04
public import RamseyK4Certs.WitnessData.SpBlock05
public import RamseyK4Certs.WitnessData.PackFwd05
public import RamseyK4Certs.WitnessData.PackRev05
public import RamseyK4Certs.WitnessData.PackK4_05
public import RamseyK4Certs.WitnessData.SpBlock06
public import RamseyK4Certs.WitnessData.PackFwd06
public import RamseyK4Certs.WitnessData.PackRev06
public import RamseyK4Certs.WitnessData.PackK4_06
public import RamseyK4Certs.WitnessData.SpBlock07
public import RamseyK4Certs.WitnessData.PackFwd07
public import RamseyK4Certs.WitnessData.PackRev07
public import RamseyK4Certs.WitnessData.PackK4_07
public import RamseyK4Certs.WitnessData.SpBlock08
public import RamseyK4Certs.WitnessData.PackFwd08
public import RamseyK4Certs.WitnessData.PackRev08
public import RamseyK4Certs.WitnessData.PackK4_08
public import RamseyK4Certs.WitnessData.SpBlock09
public import RamseyK4Certs.WitnessData.PackFwd09
public import RamseyK4Certs.WitnessData.PackRev09
public import RamseyK4Certs.WitnessData.PackK4_09
public import RamseyK4Certs.WitnessData.SpBlock10
public import RamseyK4Certs.WitnessData.PackFwd10
public import RamseyK4Certs.WitnessData.PackRev10
public import RamseyK4Certs.WitnessData.PackK4_10
public import RamseyK4Certs.WitnessData.SpBlock11
public import RamseyK4Certs.WitnessData.PackFwd11
public import RamseyK4Certs.WitnessData.PackRev11
public import RamseyK4Certs.WitnessData.PackK4_11
public import RamseyK4Certs.WitnessData.SpBlock12
public import RamseyK4Certs.WitnessData.PackFwd12
public import RamseyK4Certs.WitnessData.PackRev12
public import RamseyK4Certs.WitnessData.PackK4_12
public import RamseyK4Certs.WitnessData.SpBlock13
public import RamseyK4Certs.WitnessData.PackFwd13
public import RamseyK4Certs.WitnessData.PackRev13
public import RamseyK4Certs.WitnessData.PackK4_13
public import RamseyK4Certs.WitnessData.SpBlock14
public import RamseyK4Certs.WitnessData.PackFwd14
public import RamseyK4Certs.WitnessData.PackRev14
public import RamseyK4Certs.WitnessData.PackK4_14
public import RamseyK4Certs.WitnessData.SpBlock15
public import RamseyK4Certs.WitnessData.PackFwd15
public import RamseyK4Certs.WitnessData.PackRev15
public import RamseyK4Certs.WitnessData.PackK4_15
import RamseyK4Certs.WitnessData.BlockCert02

@[expose] public section

namespace RamseyK4Certs.WitnessData

def fw_fwd (e : Nat) : List Nat := if Nat.ble e 623 then FWData0.getFwd e else FWData1.getFwd e
def fw_rev (e : Nat) : List Nat := if Nat.ble e 623 then FWData0.getRev e else FWData1.getRev e
def spBlock (e : Nat) : List (List Nat) := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then SpBlock00.get e else SpBlock01.get e) else (if Nat.ble e 233 then SpBlock02.get e else SpBlock03.get e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then SpBlock04.get e else SpBlock05.get e) else (if Nat.ble e 545 then SpBlock06.get e else SpBlock07.get e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then SpBlock08.get e else SpBlock09.get e) else (if Nat.ble e 857 then SpBlock10.get e else SpBlock11.get e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then SpBlock12.get e else SpBlock13.get e) else (if Nat.ble e 1169 then SpBlock14.get e else SpBlock15.get e))))
def pA_fwd (e : Nat) : List Nat := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then PackFwd00.getPA e else PackFwd01.getPA e) else (if Nat.ble e 233 then PackFwd02.getPA e else PackFwd03.getPA e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then PackFwd04.getPA e else PackFwd05.getPA e) else (if Nat.ble e 545 then PackFwd06.getPA e else PackFwd07.getPA e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then PackFwd08.getPA e else PackFwd09.getPA e) else (if Nat.ble e 857 then PackFwd10.getPA e else PackFwd11.getPA e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then PackFwd12.getPA e else PackFwd13.getPA e) else (if Nat.ble e 1169 then PackFwd14.getPA e else PackFwd15.getPA e))))
def pC_fwd (e : Nat) : List Nat := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then PackFwd00.getPC e else PackFwd01.getPC e) else (if Nat.ble e 233 then PackFwd02.getPC e else PackFwd03.getPC e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then PackFwd04.getPC e else PackFwd05.getPC e) else (if Nat.ble e 545 then PackFwd06.getPC e else PackFwd07.getPC e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then PackFwd08.getPC e else PackFwd09.getPC e) else (if Nat.ble e 857 then PackFwd10.getPC e else PackFwd11.getPC e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then PackFwd12.getPC e else PackFwd13.getPC e) else (if Nat.ble e 1169 then PackFwd14.getPC e else PackFwd15.getPC e))))
def pA_rev (e : Nat) : List Nat := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then PackRev00.getPA e else PackRev01.getPA e) else (if Nat.ble e 233 then PackRev02.getPA e else PackRev03.getPA e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then PackRev04.getPA e else PackRev05.getPA e) else (if Nat.ble e 545 then PackRev06.getPA e else PackRev07.getPA e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then PackRev08.getPA e else PackRev09.getPA e) else (if Nat.ble e 857 then PackRev10.getPA e else PackRev11.getPA e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then PackRev12.getPA e else PackRev13.getPA e) else (if Nat.ble e 1169 then PackRev14.getPA e else PackRev15.getPA e))))
def pC_rev (e : Nat) : List Nat := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then PackRev00.getPC e else PackRev01.getPC e) else (if Nat.ble e 233 then PackRev02.getPC e else PackRev03.getPC e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then PackRev04.getPC e else PackRev05.getPC e) else (if Nat.ble e 545 then PackRev06.getPC e else PackRev07.getPC e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then PackRev08.getPC e else PackRev09.getPC e) else (if Nat.ble e 857 then PackRev10.getPC e else PackRev11.getPC e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then PackRev12.getPC e else PackRev13.getPC e) else (if Nat.ble e 1169 then PackRev14.getPC e else PackRev15.getPC e))))
def fce96 (e : Nat) : List Nat := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then PackK4_00.getFce96 e else PackK4_01.getFce96 e) else (if Nat.ble e 233 then PackK4_02.getFce96 e else PackK4_03.getFce96 e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then PackK4_04.getFce96 e else PackK4_05.getFce96 e) else (if Nat.ble e 545 then PackK4_06.getFce96 e else PackK4_07.getFce96 e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then PackK4_08.getFce96 e else PackK4_09.getFce96 e) else (if Nat.ble e 857 then PackK4_10.getFce96 e else PackK4_11.getFce96 e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then PackK4_12.getFce96 e else PackK4_13.getFce96 e) else (if Nat.ble e 1169 then PackK4_14.getFce96 e else PackK4_15.getFce96 e))))
def spW (e : Nat) : List (List Nat) := (if Nat.ble e 623 then (if Nat.ble e 311 then (if Nat.ble e 155 then (if Nat.ble e 77 then PackK4_00.getSpW e else PackK4_01.getSpW e) else (if Nat.ble e 233 then PackK4_02.getSpW e else PackK4_03.getSpW e)) else (if Nat.ble e 467 then (if Nat.ble e 389 then PackK4_04.getSpW e else PackK4_05.getSpW e) else (if Nat.ble e 545 then PackK4_06.getSpW e else PackK4_07.getSpW e))) else (if Nat.ble e 935 then (if Nat.ble e 779 then (if Nat.ble e 701 then PackK4_08.getSpW e else PackK4_09.getSpW e) else (if Nat.ble e 857 then PackK4_10.getSpW e else PackK4_11.getSpW e)) else (if Nat.ble e 1091 then (if Nat.ble e 1013 then PackK4_12.getSpW e else PackK4_13.getSpW e) else (if Nat.ble e 1169 then PackK4_14.getSpW e else PackK4_15.getSpW e))))

def pADir (a b : Nat) : List Nat :=
  if Nat.ble (Nat.add a 1) b then pA_fwd (edgeId a b) else pA_rev (edgeId b a)
def pCDir (a b : Nat) : List Nat :=
  if Nat.ble (Nat.add a 1) b then pC_fwd (edgeId a b) else pC_rev (edgeId b a)
def fwDir (a b : Nat) : List Nat :=
  if Nat.ble (Nat.add a 1) b then fw_fwd (edgeId a b) else fw_rev (edgeId b a)

end RamseyK4Certs.WitnessData
