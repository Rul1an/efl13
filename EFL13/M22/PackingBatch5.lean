module
public import EFL13.M22.PackingGeometry
public import EFL13.M22.Witnesses
@[expose] public section

namespace EFLM22Eleven
open EFL13RankSixCatalogue

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def tree20 : Tree := .split 18 [(34,.split 19 [(66,.split 8 [(257,.split 9 [(513,.split 11 [(2049,.split 10 [(5121,.split 24 [(2178,.split 25 [])])]),(3073,.split 12 [(4097,.split 24 [(2178,.split 25 [])])])]),(2561,.split 10 [(1025,.split 12 [(4097,.split 24 [(2178,.split 25 [])])]),(5121,.split 24 [(2050,.split 20 [(130,.split 25 []),(4226,.split 38 [(4100,.split 116 [])])]),(2178,.split 25 [(4098,.split 38 [(4100,.split 50 [(3080,.split 45 [(328,.split 46 [])])]),(4228,.split 116 [(4352,.split 35 [(580,.split 36 [])])])])])])])]),(4353,.split 9 [(513,.split 10 [(1025,.split 11 [(2049,.split 24 [(2178,.split 25 [])])]),(3073,.split 24 [(2050,.split 20 [(130,.split 25 []),(4226,.split 38 [(4100,.split 142 []),(5124,.split 32 [(68,.split 87 []),(580,.split 33 [(132,.split 50 [(2184,.split 128 [])])])])])]),(2178,.split 25 [(4098,.split 50 [(2056,.split 128 [])])])])]),(2561,.split 10 [(1025,.split 24 [(2050,.split 20 [(130,.split 25 []),(4226,.split 38 [(4100,.split 142 []),(5124,.split 32 [(68,.split 87 []),(580,.split 33 [(132,.split 57 [(1072,.split 60 [(400,.split 61 [])])])])])])]),(2178,.split 25 [(4098,.split 50 [(2056,.split 141 []),(3080,.split 45 [(72,.split 86 []),(328,.split 46 [(136,.split 57 [(1072,.split 60 [(400,.split 61 [])])])])])])])])])])])])]
theorem covers20 : check (witnesses.map (List.map Prod.fst)) 17 tree20
    pool (initial [31,225,1794,2340,4648,6224]) 5 [31,225,1794,2340,4648,6224] = true := by decide +kernel

def tree21 : Tree := .split 10 [(1025,.split 18 [(34,.split 57 [(48,.split 75 [(1056,.split 8 [(257,.split 12 []),(4353,.split 9 [(513,.split 11 []),(2561,.split 19 [(66,.split 24 [(2178,.split 25 [])]),(2114,.split 20 [(130,.split 25 []),(4226,.split 38 [(4100,.split 90 []),(4164,.split 35 [(516,.split 33 [(1156,.split 49 [(1096,.split 47 [(392,.split 50 [])])])]),(644,.split 36 [(1028,.split 50 [(2184,.split 101 [])])])])])]),(4162,.split 20 [(130,.split 24 []),(2178,.split 38 [(4100,.split 103 []),(4228,.split 35 [(516,.split 32 [(1092,.split 49 [(1160,.split 47 [(328,.split 50 [])])])]),(580,.split 36 [(1028,.split 50 [(2120,.split 88 [])])])])])])])])])])])])]
theorem covers21 : check (witnesses.map (List.map Prod.fst)) 17 tree21
    pool (initial [31,225,1794,2340,4648,7184]) 5 [31,225,1794,2340,4648,7184] = true := by decide +kernel

def tree22 : Tree := .split 8 [(257,.split 9 [(513,.split 10 [(1025,.split 11 [(2049,.split 12 [(4097,.split 18 [(4130,.split 19 [])])]),(6145,.split 24 [(2050,.split 18 [(34,.split 19 [(4162,.split 20 [])]),(4130,.split 19 [(66,.split 20 [])])])])]),(5121,.split 11 [(2049,.split 18 [(34,.split 19 [(66,.split 20 [(4226,.split 24 [])]),(4162,.split 20 [(130,.split 24 [])])]),(4130,.split 19 [(66,.split 20 [(130,.split 24 [])])])])])]),(4609,.split 10 [(1025,.split 11 [(2049,.split 18 [(34,.split 19 [(66,.split 20 [(4226,.split 24 [])]),(4162,.split 20 [(130,.split 24 [])])]),(4130,.split 19 [(66,.split 20 [(130,.split 24 [])])])])])])]),(4353,.split 9 [(513,.split 10 [(1025,.split 11 [(2049,.split 18 [(34,.split 19 [(66,.split 20 [(4226,.split 24 [])]),(4162,.split 20 [(130,.split 24 [])])]),(4130,.split 19 [(66,.split 20 [(130,.split 24 [])])])])])])])]
theorem covers22 : check (witnesses.map (List.map Prod.fst)) 17 tree22
    pool (initial [31,225,1794,2340,2632,3216]) 5 [31,225,1794,2340,2632,3216] = true := by decide +kernel

def tree23 : Tree := .split 63 [(2064,.split 8 [(257,.split 9 [(513,.split 10 [(1025,.split 141 [(3072,.split 11 [(6145,.split 18 [(4130,.split 19 [])])])]),(3073,.split 12 [(4097,.split 18 [(34,.split 19 [(4162,.split 155 [])]),(4130,.split 19 [(66,.split 155 [])])])])]),(4609,.split 10 [(1025,.split 11 [(2049,.split 141 [(3072,.split 18 [(4130,.split 19 [])])])]),(3073,.split 18 [(34,.split 19 [(66,.split 20 [(130,.split 102 []),(2178,.split 25 [(4098,.split 155 [])])]),(4162,.split 38 [(4100,.split 155 [(6144,.split 20 [(2178,.split 32 [(1092,.split 33 [(644,.split 46 [(392,.split 116 [])])])])])])])]),(4130,.split 19 [(66,.split 155 [(6144,.split 20 [(130,.split 24 []),(2178,.split 33 [(132,.split 35 []),(644,.split 36 [(1028,.split 88 []),(1092,.split 38 [(4100,.split 44 [(1064,.split 46 [(392,.split 51 [])])])])])])])])])])])]),(4353,.split 9 [(513,.split 10 [(1025,.split 11 [(2049,.split 141 [(3072,.split 18 [(4130,.split 19 [])])])]),(3073,.split 18 [(34,.split 19 [(66,.split 20 [(130,.split 102 []),(2178,.split 25 [(4098,.split 155 [])])]),(4162,.split 155 [(6144,.split 20 [(130,.split 24 []),(2178,.split 32 [(68,.split 36 []),(1092,.split 33 [(132,.split 100 []),(644,.split 38 [(4100,.split 46 [(392,.split 49 [(1064,.split 51 [])])])])])])])])]),(4130,.split 19 [(66,.split 51 [(4104,.split 155 [(6144,.split 20 [(2178,.split 33 [(644,.split 129 [])])])])])])])])])])]
theorem covers23 : check (witnesses.map (List.map Prod.fst)) 17 tree23
    pool (initial [31,225,1794,2340,2632,5264]) 5 [31,225,1794,2340,2632,5264] = true := by decide +kernel

end EFLM22Eleven
