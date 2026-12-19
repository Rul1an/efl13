module
public import EFL13.M22.PackingGeometry
public import EFL13.M22.Witnesses
@[expose] public section

namespace EFLM22Eleven
open EFL13RankSixCatalogue

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def tree4 : Tree := .split 9 [(513,.split 10 [(1025,.split 48 [(520,.split 61 [(528,.split 18 [(34,.split 21 [(386,.split 23 [(5122,.split 31 [(2084,.split 34 [(324,.split 36 [])])])])]),(4130,.split 21 [(258,.split 20 [(1154,.split 31 [(2084,.split 44 [])])]),(386,.split 23 [(1026,.split 31 [(2084,.split 44 [])])])])])])])])]
theorem covers4 : check (witnesses.map (List.map Prod.fst)) 17 tree4
    pool (initial [31,225,1824,6401,2626,4740]) 5 [31,225,1824,6401,2626,4740] = true := by decide +kernel

def tree5 : Tree := .split 9 [(513,.split 10 [(1025,.split 23 [(1026,.split 35 [(516,.split 18 [(34,.split 25 []),(4130,.split 20 [(130,.split 21 []),(386,.split 31 [(36,.split 37 []),(2084,.split 44 [(40,.split 57 [])])])])])])])])]
theorem covers5 : check (witnesses.map (List.map Prod.fst)) 17 tree5
    pool (initial [31,225,1824,6401,2626,5252]) 5 [31,225,1824,6401,2626,5252] = true := by decide +kernel

def tree6 : Tree := .split 31 [(36,.split 44 [(40,.split 57 [(48,.split 8 [(257,.split 9 [(513,.split 11 [(3073,.split 12 [])]),(2561,.split 10 [(1025,.split 12 []),(5121,.split 19 [(66,.split 21 [(386,.split 22 [])]),(1090,.split 58 [(80,.split 21 [(386,.split 22 [])])])])])]),(4353,.split 9 [(513,.split 10 [(1025,.split 11 []),(3073,.split 19 [(66,.split 21 [(386,.split 22 [])]),(1090,.split 58 [(80,.split 21 [(386,.split 22 [])])])])]),(2561,.split 10 [(1025,.split 19 [(66,.split 21 [(386,.split 22 [])]),(1090,.split 58 [(80,.split 21 [(386,.split 22 [])])])])])])])])])]
theorem covers6 : check (witnesses.map (List.map Prod.fst)) 17 tree6
    pool (initial [31,225,1824,6178,2372,4680]) 5 [31,225,1824,6178,2372,4680] = true := by decide +kernel

def tree7 : Tree := .split 8 [(257,.split 21 [(258,.split 31 [(36,.split 44 [(40,.split 57 [(48,.split 60 [])])])])])]
theorem covers7 : check (witnesses.map (List.map Prod.fst)) 17 tree7
    pool (initial [31,225,1824,6178,2372,4488]) 5 [31,225,1824,6178,2372,4488] = true := by decide +kernel

end EFLM22Eleven
