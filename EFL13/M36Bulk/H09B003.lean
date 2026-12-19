module
public import EFL13.M36Bulk.H08B003
public import EFL13.M36Bulk.H08B004
public import EFL13.M36Bulk.H08B005
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T128
public import EFL13.M36Tree.T129
public import EFL13.M36Tree.T139
public import EFL13.M36Tree.T140
public import EFL13.M36Tree.T141
public import EFL13.M36Tree.T142
public import EFL13.M36Tree.T143
@[expose] public section

namespace EFLM36Bulk.D001N107
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,36,36,34,34,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N108.done,EFLM36Bulk.D001N113.done,EFLM36Bulk.D001N114.done,EFLM36Bulk.D001N115.done,True.intro⟩
end EFLM36Bulk.D001N107

namespace EFLM36Bulk.D001N123
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,40,36,34,34,34,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false],[false,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N124.done,EFLM36Bulk.D001N125.done,EFLM36Bulk.D001N126.done,EFLM36Bulk.D001N127.done,True.intro⟩
end EFLM36Bulk.D001N123

namespace EFLM36Bulk.D001N137
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T141.g1137,[11,9,10,3,4,0,1,2,5,6,7,8,12]⟩,⟨EFLM36Tree.T140.g1131,[11,9,10,3,4,1,0,5,6,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1131,[11,9,10,3,4,0,5,1,6,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,9,10,4,7,3,0,1,2,5,6,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,9,10,4,7,3,0,5,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,9,10,4,7,0,3,1,2,5,6,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,9,10,4,7,0,1,3,2,5,6,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,10,9,4,6,5,2,7,1,0,3,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,9,10,4,7,0,5,3,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,10,9,4,6,2,7,5,1,0,3,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,9,10,4,6,1,3,0,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,9,10,4,6,1,0,3,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,10,9,4,7,2,5,6,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,10,9,4,7,2,1,6,3,0,5,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,10,9,4,7,2,1,6,0,5,3,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,false,false,false,true,false]] 9 [40,36,36,36,34,34,34,33,0] [1,1,1,1,1,1,1,1,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N137

namespace EFLM36Bulk.D001N138
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T140.g1134,[11,9,10,7,4,3,0,1,2,5,6,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,9,10,7,4,3,0,5,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,9,10,7,4,0,3,1,2,5,6,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,9,10,7,4,0,1,3,2,5,6,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,10,9,6,4,5,2,7,1,0,3,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,9,10,7,4,0,5,3,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,10,9,6,4,2,7,5,1,0,3,8,12]⟩,⟨EFLM36Tree.T140.g1130,[11,9,10,6,7,3,4,0,1,2,5,8,12]⟩,⟨EFLM36Tree.T140.g1130,[11,9,10,6,7,3,0,4,1,2,5,8,12]⟩,⟨EFLM36Tree.T140.g1135,[11,10,9,5,6,4,2,7,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1130,[11,9,10,6,7,0,3,4,1,2,5,8,12]⟩,⟨EFLM36Tree.T140.g1135,[11,10,9,5,6,2,7,4,0,1,3,8,12]⟩,⟨EFLM36Tree.T140.g1129,[11,9,10,7,5,0,3,4,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1136,[11,9,10,7,6,1,3,0,2,5,4,8,12]⟩,⟨EFLM36Tree.T140.g1136,[11,9,10,7,6,1,0,3,2,5,4,8,12]⟩,⟨EFLM36Tree.T140.g1129,[11,10,9,5,7,2,1,6,0,3,4,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,36,36,36,35,34,34,32,0] [1,1,1,1,0,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N138

namespace EFLM36Bulk.D001N139
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T140.g1133,[11,9,10,6,4,1,3,0,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1133,[11,9,10,6,4,1,0,3,5,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1134,[11,10,9,7,4,2,5,6,0,1,3,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,10,9,7,4,2,1,6,3,0,5,8,12]⟩,⟨EFLM36Tree.T139.g1127,[11,10,9,7,4,2,1,6,0,5,3,8,12]⟩,⟨EFLM36Tree.T140.g1129,[11,9,10,5,7,0,3,4,2,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1136,[11,9,10,6,7,1,3,0,2,5,4,8,12]⟩,⟨EFLM36Tree.T140.g1136,[11,9,10,6,7,1,0,3,2,5,4,8,12]⟩,⟨EFLM36Tree.T140.g1129,[11,10,9,7,5,2,1,6,0,3,4,8,12]⟩,⟨EFLM36Tree.T140.g1135,[11,9,10,5,6,0,1,3,4,2,7,8,12]⟩,⟨EFLM36Tree.T140.g1135,[11,9,10,5,6,0,1,3,2,7,4,8,12]⟩,⟨EFLM36Tree.T140.g1130,[11,10,9,6,7,1,2,5,0,3,4,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[false,true,false,false,false,false,false,false,false]] 9 [40,37,36,36,34,34,34,32,0] [1,0,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N139

namespace EFLM36Bulk.D001N140
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T139.g1128,[11,9,10,2,7,3,4,0,5,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1128,[11,9,10,2,7,3,0,4,5,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1132,[11,9,10,2,7,3,0,1,5,6,4,8,12]⟩,⟨EFLM36Tree.T139.g1126,[11,9,10,2,7,3,0,5,4,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1126,[11,9,10,2,7,3,0,5,1,6,4,8,12]⟩,⟨EFLM36Tree.T139.g1128,[11,9,10,2,7,0,3,4,5,1,6,8,12]⟩,⟨EFLM36Tree.T140.g1132,[11,9,10,2,7,0,3,1,5,6,4,8,12]⟩,⟨EFLM36Tree.T140.g1132,[11,9,10,2,7,0,1,3,5,6,4,8,12]⟩,⟨EFLM36Tree.T139.g1128,[11,10,9,2,7,5,1,6,0,3,4,8,12]⟩,⟨EFLM36Tree.T139.g1126,[11,9,10,2,7,0,5,3,4,1,6,8,12]⟩,⟨EFLM36Tree.T139.g1126,[11,9,10,2,7,0,5,3,1,6,4,8,12]⟩,⟨EFLM36Tree.T139.g1128,[11,10,9,2,7,1,6,5,0,3,4,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,36,36,36,34,34,34,32,0] [0,1,1,1,1,1,1,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N140

namespace EFLM36Bulk.D001N142
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,false,false,false,false,true,false,false]] 9 [40,38,36,36,34,34,33,32,0] [1,0,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false],[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N143.done,EFLM36Bulk.D001N144.done,EFLM36Bulk.D001N145.done,EFLM36Bulk.D001N146.done,True.intro⟩
end EFLM36Bulk.D001N142

namespace EFLM36Bulk.D001N147
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1047,[11,9,10,6,4,5,1,2,0,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1042,[11,9,10,6,4,5,1,3,0,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1156,[11,9,10,7,5,4,3,1,2,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1042,[11,9,10,6,4,5,3,1,0,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1156,[11,9,10,7,5,4,1,3,2,6,0,8,12]⟩,⟨EFLM36Tree.T143.g1155,[11,10,9,6,5,4,2,7,1,3,0,8,12]⟩,⟨EFLM36Tree.T142.g1147,[11,9,10,6,7,4,5,3,1,2,0,8,12]⟩,⟨EFLM36Tree.T143.g1157,[11,9,10,7,6,4,1,3,2,5,8,0,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,false,false,true,false,false,false,false]] 9 [40,38,36,36,35,34,32,32,0] [1,0,1,1,0,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N147

namespace EFLM36Bulk.D001N148
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T129.g1042,[11,10,9,6,4,5,0,2,1,3,8,7,12]⟩,⟨EFLM36Tree.T129.g1042,[11,10,9,6,4,5,0,2,3,1,8,7,12]⟩,⟨EFLM36Tree.T143.g1155,[11,9,10,6,5,4,1,3,2,7,0,8,12]⟩,⟨EFLM36Tree.T129.g1047,[11,10,9,6,4,5,0,3,1,2,8,7,12]⟩,⟨EFLM36Tree.T143.g1156,[11,10,9,7,5,4,2,6,1,3,0,8,12]⟩,⟨EFLM36Tree.T143.g1157,[11,9,10,6,7,4,1,3,2,5,8,0,12]⟩,⟨EFLM36Tree.T142.g1147,[11,10,9,6,7,4,1,2,5,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,false,false,false,false,false,false]] 9 [40,38,37,36,34,34,32,32,0] [1,0,0,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N148

namespace EFLM36Bulk.D001N149
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T128.g1039,[11,9,10,0,6,5,1,3,4,2,7,8,12]⟩,⟨EFLM36Tree.T128.g1039,[11,9,10,0,6,5,1,3,2,4,7,8,12]⟩,⟨EFLM36Tree.T142.g1145,[11,9,10,2,7,4,5,3,1,6,0,8,12]⟩,⟨EFLM36Tree.T129.g1044,[11,9,10,0,6,5,1,2,3,4,7,8,12]⟩,⟨EFLM36Tree.T142.g1151,[11,9,10,2,7,4,3,1,6,5,8,0,12]⟩,⟨EFLM36Tree.T142.g1151,[11,9,10,2,7,4,1,3,6,5,8,0,12]⟩,⟨EFLM36Tree.T142.g1145,[11,10,9,2,7,4,1,6,5,3,0,8,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[true,false,false,false,false,false,false,false,false]] 9 [41,38,36,36,34,34,32,32,0] [0,0,1,1,1,1,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N149

namespace EFLM36Bulk.D001N153
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,36,36,36,34,34,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N154.done,EFLM36Bulk.D001N159.done,EFLM36Bulk.D001N160.done,True.intro⟩
end EFLM36Bulk.D001N153

namespace EFLM36Bulk.D001N167
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,false,false]] 9 [40,36,36,34,34,34,32,32,0] [1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false],[false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N168.done,EFLM36Bulk.D001N169.done,EFLM36Bulk.D001N170.done,True.intro⟩
end EFLM36Bulk.D001N167
