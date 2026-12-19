module
public import EFL13.M29Three.A04
@[expose] public section
namespace EFLM29Three.V04_00
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A04
def a0 : List Nat := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212]
private def rs0 : List Entry := []
theorem c0 : Covered es (part o f a0 qs) := certify es classes accepted rs0 (by decide +kernel) (by decide +kernel)
def a1 : List Nat := [216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,1031,1035]
private def rs1 : List Entry := []
theorem c1 : Covered es (part o f a1 qs) := certify es classes accepted rs1 (by decide +kernel) (by decide +kernel)
def a2 : List Nat := [1037,1038,1043,1045,1046,1049,1050,1052,1059,1061,1062,1065,1066,1068,1073,1074,1076,1080,1091,1093,1094,1097,1098,1100,1105,1106,1108,1112,1121,1122,1124,1128,1136,1155,1157,1158,1161,1162,1164,1169,1170,1172,1176,1185,1186,1188,1192,1200,1217,1218,1220,1224,1232,1248,1283,1285,1286,1289,1290,1292,1297,1298,1300,1304]
private def rs2 : List Entry := []
theorem c2 : Covered es (part o f a2 qs) := certify es classes accepted rs2 (by decide +kernel) (by decide +kernel)
def a3 : List Nat := [1313,1314,1316,1320,1328,1345,1346,1348,1352,1360,1376,1409,1410,1412,1416,1424,1440,1472,2055,2059,2061,2062,2067,2069,2070,2073,2074,2076,2083,2085,2086,2089,2090,2092,2097,2098,2100,2104,2115,2117,2118,2121,2122,2124,2129,2130,2132,2136,2145,2146,2148,2152,2160,2179,2181,2182,2185,2186,2188,2193,2194,2196,2200,2209]
private def rs3 : List Entry := []
theorem c3 : Covered es (part o f a3 qs) := certify es classes accepted rs3 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V04_00
