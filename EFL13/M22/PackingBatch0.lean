module
public import EFL13.M22.PackingGeometry
public import EFL13.M22.Witnesses
@[expose] public section

namespace EFLM22Eleven
open EFL13RankSixCatalogue

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def tree0 : Tree := .split 5 [(33,.split 18 [(34,.split 31 [(36,.split 7 [(129,.split 11 [(2049,.split 8 [(1281,.split 19 [(2114,.split 21 [(770,.split 47 [])])])])]),(2177,.split 8 [(257,.split 10 [(1025,.split 19 [(2114,.split 50 [])])]),(1281,.split 19 [(66,.split 24 [(2050,.split 21 [(770,.split 47 [])])]),(2114,.split 50 [(2056,.split 63 [(2064,.split 21 [(770,.split 47 [])])])])])])])])])]
theorem covers0 : check (witnesses.map (List.map Prod.fst)) 17 tree0
    pool (initial [31,480,3616,4673,5250,6404]) 5 [31,480,3616,4673,5250,6404] = true := by decide +kernel

def tree1 : Tree := .split 8 [(257,.split 9 [(513,.split 10 [(1025,.split 11 [(2049,.split 12 [(4097,.split 22 [(642,.split 23 [(1090,.split 24 [])])])]),(6145,.split 64 [(4112,.split 22 [(514,.split 20 [(2178,.split 19 [(1090,.split 33 [(388,.split 36 [(1060,.split 37 [])])])])]),(642,.split 23 [(1026,.split 19 [(2114,.split 34 [(388,.split 36 [(1060,.split 37 [])])])]),(1090,.split 24 [(2050,.split 34 [(388,.split 36 [(1060,.split 37 [])])])])])])])])])])]
theorem covers1 : check (witnesses.map (List.map Prod.fst)) 17 tree1
    pool (initial [31,225,3840,4386,4676,5256]) 5 [31,225,3840,4386,4676,5256] = true := by decide +kernel

def tree2 : Tree := .split 9 [(513,.split 10 [(1025,.split 18 [(34,.split 21 [(258,.split 31 [(36,.split 34 [(324,.split 36 [(3076,.split 33 [(644,.split 38 [])])]),(388,.split 35 [(4612,.split 32 [(1092,.split 37 [])])])]),(2084,.split 36 [(1028,.split 44 [(4136,.split 57 [])]),(1092,.split 34 [(260,.split 33 [(644,.split 38 [])]),(388,.split 35 [(516,.split 38 []),(4612,.split 44 [(40,.split 47 [(328,.split 51 [])]),(4136,.split 57 [(48,.split 45 [(328,.split 60 [])])])])])])]),(4132,.split 35 [(516,.split 44 [(2088,.split 57 [])]),(644,.split 34 [(260,.split 32 [(1092,.split 37 [])]),(324,.split 36 [(1028,.split 37 []),(3076,.split 44 [(40,.split 47 [(392,.split 50 [])]),(2088,.split 57 [(48,.split 46 [(392,.split 60 [])])])])])])])])])])])]
theorem covers2 : check (witnesses.map (List.map Prod.fst)) 17 tree2
    pool (initial [31,225,1824,6401,2626,5250]) 5 [31,225,1824,6401,2626,5250] = true := by decide +kernel

def tree3 : Tree := .split 9 [(513,.split 10 [(1025,.split 18 [(34,.split 21 [(258,.split 23 [(1026,.split 20 [(4226,.split 31 [(2084,.split 34 [(388,.split 35 [])])])]),(1154,.split 25 [(4098,.split 31 [(2084,.split 34 [(388,.split 35 [])])])])]),(386,.split 23 [(1026,.split 25 [(4098,.split 34 [])])])]),(4130,.split 21 [(258,.split 20 [(130,.split 23 [(1026,.split 31 [(2084,.split 44 [])])]),(1154,.split 31 [(36,.split 34 [(260,.split 35 [(644,.split 37 [])]),(388,.split 35 [(516,.split 37 [])])]),(2084,.split 44 [(40,.split 57 [(48,.split 34 [(388,.split 35 [])])])])])]),(386,.split 23 [(1026,.split 34 [(260,.split 31 [(36,.split 35 [(644,.split 37 [])]),(2084,.split 44 [(40,.split 57 [])])])])])])])])]
theorem covers3 : check (witnesses.map (List.map Prod.fst)) 17 tree3
    pool (initial [31,225,1824,6401,2626,5188]) 5 [31,225,1824,6401,2626,5188] = true := by decide +kernel

end EFLM22Eleven
