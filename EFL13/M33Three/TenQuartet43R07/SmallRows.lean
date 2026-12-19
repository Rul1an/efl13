module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R07.SmallPlans

@[expose] public section
namespace EFL13M33Three.TenQuartet43R07
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem inkColumns (i : Fin 124) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[37]! = planes plans 37
    rw [planes_of_ink inkPin (by decide : 37<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[38]! = planes plans 38
    rw [planes_of_ink inkPin (by decide : 38<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[39]! = planes plans 39
    rw [planes_of_ink inkPin (by decide : 39<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[40]! = planes plans 40
    rw [planes_of_ink inkPin (by decide : 40<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[41]! = planes plans 41
    rw [planes_of_ink inkPin (by decide : 41<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[42]! = planes plans 42
    rw [planes_of_ink inkPin (by decide : 42<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[43]! = planes plans 43
    rw [planes_of_ink inkPin (by decide : 43<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[44]! = planes plans 44
    rw [planes_of_ink inkPin (by decide : 44<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[45]! = planes plans 45
    rw [planes_of_ink inkPin (by decide : 45<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[46]! = planes plans 46
    rw [planes_of_ink inkPin (by decide : 46<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[47]! = planes plans 47
    rw [planes_of_ink inkPin (by decide : 47<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[48]! = planes plans 48
    rw [planes_of_ink inkPin (by decide : 48<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[49]! = planes plans 49
    rw [planes_of_ink inkPin (by decide : 49<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[50]! = planes plans 50
    rw [planes_of_ink inkPin (by decide : 50<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[51]! = planes plans 51
    rw [planes_of_ink inkPin (by decide : 51<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[52]! = planes plans 52
    rw [planes_of_ink inkPin (by decide : 52<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[53]! = planes plans 53
    rw [planes_of_ink inkPin (by decide : 53<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[54]! = planes plans 54
    rw [planes_of_ink inkPin (by decide : 54<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[55]! = planes plans 55
    rw [planes_of_ink inkPin (by decide : 55<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[56]! = planes plans 56
    rw [planes_of_ink inkPin (by decide : 56<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[57]! = planes plans 57
    rw [planes_of_ink inkPin (by decide : 57<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[58]! = planes plans 58
    rw [planes_of_ink inkPin (by decide : 58<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[59]! = planes plans 59
    rw [planes_of_ink inkPin (by decide : 59<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[60]! = planes plans 60
    rw [planes_of_ink inkPin (by decide : 60<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[61]! = planes plans 61
    rw [planes_of_ink inkPin (by decide : 61<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[62]! = planes plans 62
    rw [planes_of_ink inkPin (by decide : 62<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[63]! = planes plans 63
    rw [planes_of_ink inkPin (by decide : 63<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[64]! = planes plans 64
    rw [planes_of_ink inkPin (by decide : 64<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[65]! = planes plans 65
    rw [planes_of_ink inkPin (by decide : 65<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[66]! = planes plans 66
    rw [planes_of_ink inkPin (by decide : 66<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[67]! = planes plans 67
    rw [planes_of_ink inkPin (by decide : 67<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[68]! = planes plans 68
    rw [planes_of_ink inkPin (by decide : 68<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[69]! = planes plans 69
    rw [planes_of_ink inkPin (by decide : 69<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[70]! = planes plans 70
    rw [planes_of_ink inkPin (by decide : 70<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[71]! = planes plans 71
    rw [planes_of_ink inkPin (by decide : 71<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[72]! = planes plans 72
    rw [planes_of_ink inkPin (by decide : 72<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[73]! = planes plans 73
    rw [planes_of_ink inkPin (by decide : 73<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[74]! = planes plans 74
    rw [planes_of_ink inkPin (by decide : 74<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[75]! = planes plans 75
    rw [planes_of_ink inkPin (by decide : 75<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[76]! = planes plans 76
    rw [planes_of_ink inkPin (by decide : 76<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[77]! = planes plans 77
    rw [planes_of_ink inkPin (by decide : 77<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[78]! = planes plans 78
    rw [planes_of_ink inkPin (by decide : 78<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[79]! = planes plans 79
    rw [planes_of_ink inkPin (by decide : 79<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[80]! = planes plans 80
    rw [planes_of_ink inkPin (by decide : 80<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[81]! = planes plans 81
    rw [planes_of_ink inkPin (by decide : 81<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[82]! = planes plans 82
    rw [planes_of_ink inkPin (by decide : 82<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[83]! = planes plans 83
    rw [planes_of_ink inkPin (by decide : 83<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[84]! = planes plans 84
    rw [planes_of_ink inkPin (by decide : 84<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[85]! = planes plans 85
    rw [planes_of_ink inkPin (by decide : 85<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[86]! = planes plans 86
    rw [planes_of_ink inkPin (by decide : 86<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[87]! = planes plans 87
    rw [planes_of_ink inkPin (by decide : 87<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[88]! = planes plans 88
    rw [planes_of_ink inkPin (by decide : 88<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[89]! = planes plans 89
    rw [planes_of_ink inkPin (by decide : 89<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[90]! = planes plans 90
    rw [planes_of_ink inkPin (by decide : 90<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[91]! = planes plans 91
    rw [planes_of_ink inkPin (by decide : 91<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[92]! = planes plans 92
    rw [planes_of_ink inkPin (by decide : 92<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[93]! = planes plans 93
    rw [planes_of_ink inkPin (by decide : 93<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[94]! = planes plans 94
    rw [planes_of_ink inkPin (by decide : 94<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[95]! = planes plans 95
    rw [planes_of_ink inkPin (by decide : 95<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[96]! = planes plans 96
    rw [planes_of_ink inkPin (by decide : 96<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[97]! = planes plans 97
    rw [planes_of_ink inkPin (by decide : 97<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[98]! = planes plans 98
    rw [planes_of_ink inkPin (by decide : 98<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[99]! = planes plans 99
    rw [planes_of_ink inkPin (by decide : 99<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[100]! = planes plans 100
    rw [planes_of_ink inkPin (by decide : 100<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[101]! = planes plans 101
    rw [planes_of_ink inkPin (by decide : 101<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[102]! = planes plans 102
    rw [planes_of_ink inkPin (by decide : 102<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[103]! = planes plans 103
    rw [planes_of_ink inkPin (by decide : 103<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[104]! = planes plans 104
    rw [planes_of_ink inkPin (by decide : 104<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[105]! = planes plans 105
    rw [planes_of_ink inkPin (by decide : 105<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[106]! = planes plans 106
    rw [planes_of_ink inkPin (by decide : 106<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[107]! = planes plans 107
    rw [planes_of_ink inkPin (by decide : 107<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[108]! = planes plans 108
    rw [planes_of_ink inkPin (by decide : 108<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[109]! = planes plans 109
    rw [planes_of_ink inkPin (by decide : 109<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[110]! = planes plans 110
    rw [planes_of_ink inkPin (by decide : 110<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[111]! = planes plans 111
    rw [planes_of_ink inkPin (by decide : 111<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[112]! = planes plans 112
    rw [planes_of_ink inkPin (by decide : 112<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[113]! = planes plans 113
    rw [planes_of_ink inkPin (by decide : 113<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[114]! = planes plans 114
    rw [planes_of_ink inkPin (by decide : 114<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[115]! = planes plans 115
    rw [planes_of_ink inkPin (by decide : 115<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[116]! = planes plans 116
    rw [planes_of_ink inkPin (by decide : 116<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[117]! = planes plans 117
    rw [planes_of_ink inkPin (by decide : 117<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[118]! = planes plans 118
    rw [planes_of_ink inkPin (by decide : 118<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[119]! = planes plans 119
    rw [planes_of_ink inkPin (by decide : 119<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[120]! = planes plans 120
    rw [planes_of_ink inkPin (by decide : 120<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[121]! = planes plans 121
    rw [planes_of_ink inkPin (by decide : 121<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[122]! = planes plans 122
    rw [planes_of_ink inkPin (by decide : 122<124)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[123]! = planes plans 123
    rw [planes_of_ink inkPin (by decide : 123<124)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 124 at i
  fin_cases i
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨0,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨1,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨2,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨3,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨4,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨5,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨6,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨7,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨8,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨9,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨10,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨11,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨12,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨13,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨14,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨15,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨16,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨17,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨18,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨19,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨20,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨21,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨22,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨23,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨24,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨25,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨26,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨27,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨28,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨29,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨30,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨31,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨32,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨33,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨34,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨35,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨36,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨37,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨38,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨39,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨40,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨41,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨42,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨43,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨44,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨45,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨46,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨47,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨48,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨49,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨50,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨51,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨52,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨53,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨54,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨55,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨56,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨57,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨58,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨59,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨60,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨61,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨62,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨63,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨64,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨65,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨66,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨67,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨68,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨69,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨70,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨71,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨72,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨73,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨74,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨75,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨76,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨77,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨78,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨79,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨80,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨81,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨82,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨83,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨84,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨85,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨86,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨87,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨88,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨89,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨90,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨91,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨92,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨93,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨94,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨95,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨96,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨97,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨98,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨99,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨100,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨101,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨102,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨103,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨104,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨105,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨106,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨107,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨108,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨109,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨110,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨111,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨112,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨113,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨114,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨115,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨116,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨117,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨118,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨119,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨120,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨121,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨122,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨123,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
end EFL13M33Three.TenQuartet43R07
