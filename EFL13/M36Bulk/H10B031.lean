module
public import EFL13.M36Bulk.H09B017
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
@[expose] public section

namespace EFLM36Bulk.D003N140
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[6,0,9,7,8,1,2,5,4,3,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[6,9,0,7,8,1,2,4,5,3,10,11,12]⟩,⟨EFLM36Tree.T035.g291,[6,9,0,7,8,1,2,4,5,3,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[8,6,0,9,7,1,5,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[0,9,7,1,8,4,6,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[0,7,9,1,8,4,6,3,2,5,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[8,6,0,9,7,3,1,2,4,5,10,11,12]⟩,⟨EFLM36Tree.T043.g357,[6,7,9,0,8,2,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[8,0,5,9,7,3,4,6,1,2,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[8,5,0,9,7,3,4,1,6,2,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[8,6,0,9,7,3,5,2,4,1,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[6,9,7,0,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[8,0,6,9,7,3,5,4,2,1,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[6,7,9,0,8,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[8,6,0,9,7,3,5,2,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[0,9,7,2,8,6,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[0,7,9,2,8,6,4,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [35,32,20,20,18,17,16,0,0,0] [2,4,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N140

namespace EFLM36Bulk.D003N141
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g290,[6,0,9,7,8,1,2,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[8,0,4,9,7,2,5,6,3,1,10,11,12]⟩,⟨EFLM36Tree.T045.g373,[8,0,4,9,7,2,3,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[8,0,4,9,7,3,2,6,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [35,32,20,20,19,16,16,0,0,0] [2,4,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N141

namespace EFLM36Bulk.D003N142
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[7,0,9,6,8,4,3,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[8,6,0,9,7,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[6,9,7,0,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[8,6,0,9,7,4,3,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[8,0,6,9,7,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[8,6,0,9,7,4,3,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [35,32,21,20,18,16,16,0,0,0] [2,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N142

namespace EFLM36Bulk.D003N143
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [35,33,20,20,18,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N144.done,EFLM36Bulk.D003N145.done,EFLM36Bulk.D003N146.done,EFLM36Bulk.D003N147.done,EFLM36Bulk.D003N148.done,EFLM36Bulk.D003N149.done,EFLM36Bulk.D003N150.done,EFLM36Bulk.D003N151.done,True.intro⟩
end EFLM36Bulk.D003N143

namespace EFLM36Bulk.D003N153
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g293,[5,9,7,6,8,1,0,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[7,9,5,6,8,4,2,0,1,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [34,32,22,20,17,17,16,0,0,0] [3,4,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N153

namespace EFLM36Bulk.D003N154
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[7,9,5,6,8,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [34,32,22,21,17,16,16,0,0,0] [3,4,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N154

namespace EFLM36Bulk.D003N155
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[7,0,9,8,6,5,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[7,0,9,8,6,5,4,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[7,0,9,8,6,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[7,9,1,0,8,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[7,0,9,8,6,4,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[7,0,9,8,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[7,1,9,8,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[7,9,1,0,8,4,3,5,6,2,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[7,1,9,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[7,9,1,6,8,3,2,5,0,4,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[7,9,2,0,8,3,4,6,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [34,33,22,20,17,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N155

namespace EFLM36Bulk.D003N156
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g268,[7,0,9,8,6,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T047.g387,[7,9,1,0,8,3,5,4,6,2,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [34,33,22,21,16,16,16,0,0,0] [3,3,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N156

namespace EFLM36Bulk.D003N157
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[7,9,0,6,8,4,3,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[8,0,6,9,7,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[6,7,9,0,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[8,0,6,9,7,4,3,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[8,6,0,9,7,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[8,0,6,9,7,4,3,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [35,32,22,20,17,16,16,0,0,0] [2,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N157

namespace EFLM36Bulk.D003N158
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g384,[8,6,0,9,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [35,32,22,21,16,16,16,0,0,0] [2,4,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N158

namespace EFLM36Bulk.D003N159
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g414,[7,0,9,6,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[6,0,9,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[6,0,9,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[7,5,9,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[7,5,9,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[5,7,9,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[6,7,9,1,8,2,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[0,7,9,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [35,33,22,20,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N159

namespace EFLM36Bulk.D003N161
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g315,[5,9,6,8,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[5,9,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[5,9,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[8,9,6,5,7,0,4,1,3,2,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[5,9,8,6,7,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[7,9,5,8,6,3,0,2,1,4,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[7,9,0,8,6,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[0,9,7,6,8,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[5,9,8,7,6,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[0,9,7,8,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[6,9,8,5,7,1,3,0,4,2,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[5,9,7,8,6,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[7,9,5,6,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[5,9,7,6,8,1,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[7,9,0,6,8,2,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [34,34,20,20,17,17,16,0,0,0] [3,3,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N161
