module
public import EFL13.M36Bulk.H10B025
public import EFL13.M36Bulk.H10B026
public import EFL13.M36Bulk.H10B027
public import EFL13.M36Bulk.H10B028
public import EFL13.M36Bulk.H10B029
public import EFL13.M36Bulk.H10B030
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
@[expose] public section

namespace EFLM36Bulk.D003N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,17,17,10,10,10,8,8,0,0,0] [3,3,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N035.done,EFLM36Bulk.D003N036.done,EFLM36Bulk.D003N037.done,EFLM36Bulk.D003N038.done,EFLM36Bulk.D003N039.done,EFLM36Bulk.D003N040.done,EFLM36Bulk.D003N041.done,EFLM36Bulk.D003N042.done,True.intro⟩
end EFLM36Bulk.D003N034

namespace EFLM36Bulk.D003N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g296,[6,8,9,5,7,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[6,8,9,5,7,0,2,4,1,3,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[6,8,9,7,5,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[6,8,9,5,7,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[6,8,9,7,5,3,2,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [18,16,16,10,10,9,9,9,0,0,0] [3,4,4,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N044

namespace EFLM36Bulk.D003N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g293,[6,8,9,5,7,3,2,0,4,1,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[6,8,9,5,7,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[6,8,9,7,5,3,2,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[6,8,9,7,5,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[6,8,9,5,7,3,2,4,1,0,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[6,8,9,7,5,3,2,4,1,0,10,11,12]⟩,⟨EFLM36Tree.T036.g300,[6,8,9,5,7,2,3,1,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false,false]] 11 [18,16,16,11,10,9,9,8,0,0,0] [3,4,4,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N045

namespace EFLM36Bulk.D003N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[6,8,9,7,5,2,3,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T036.g301,[6,8,9,5,7,2,3,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T037.g308,[6,8,9,5,7,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,16,16,11,11,9,8,8,0,0,0] [3,4,4,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N046

namespace EFLM36Bulk.D003N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [18,17,16,10,10,9,9,8,0,0,0] [3,3,4,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,true,false,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false],[false,true,false,false,true,false,true,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,true,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,false,true,false,false,false],[true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N048.done,EFLM36Bulk.D003N049.done,EFLM36Bulk.D003N050.done,EFLM36Bulk.D003N051.done,EFLM36Bulk.D003N052.done,EFLM36Bulk.D003N053.done,EFLM36Bulk.D003N054.done,EFLM36Bulk.D003N055.done,EFLM36Bulk.D003N056.done,EFLM36Bulk.D003N057.done,EFLM36Bulk.D003N058.done,EFLM36Bulk.D003N059.done,EFLM36Bulk.D003N060.done,EFLM36Bulk.D003N061.done,EFLM36Bulk.D003N062.done,EFLM36Bulk.D003N063.done,EFLM36Bulk.D003N064.done,EFLM36Bulk.D003N065.done,True.intro⟩
end EFLM36Bulk.D003N047

namespace EFLM36Bulk.D003N066
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false]] 11 [18,17,16,11,10,9,8,8,0,0,0] [3,3,4,0,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N067.done,EFLM36Bulk.D003N068.done,EFLM36Bulk.D003N069.done,EFLM36Bulk.D003N070.done,EFLM36Bulk.D003N071.done,EFLM36Bulk.D003N072.done,EFLM36Bulk.D003N073.done,EFLM36Bulk.D003N074.done,EFLM36Bulk.D003N075.done,EFLM36Bulk.D003N076.done,EFLM36Bulk.D003N077.done,EFLM36Bulk.D003N078.done,EFLM36Bulk.D003N079.done,EFLM36Bulk.D003N080.done,True.intro⟩
end EFLM36Bulk.D003N066

namespace EFLM36Bulk.D003N081
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g298,[8,6,5,9,7,2,3,1,0,4,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[8,6,5,9,7,2,3,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[6,8,9,5,7,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[6,8,9,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[8,6,0,9,7,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[6,8,9,1,7,2,3,5,0,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false]] 11 [18,17,16,11,11,8,8,8,0,0,0] [3,3,4,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N081

namespace EFLM36Bulk.D003N082
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [18,17,17,10,10,9,8,8,0,0,0] [3,3,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N083.done,EFLM36Bulk.D003N084.done,EFLM36Bulk.D003N085.done,EFLM36Bulk.D003N086.done,EFLM36Bulk.D003N087.done,EFLM36Bulk.D003N088.done,EFLM36Bulk.D003N089.done,EFLM36Bulk.D003N090.done,EFLM36Bulk.D003N091.done,EFLM36Bulk.D003N092.done,EFLM36Bulk.D003N093.done,EFLM36Bulk.D003N105.done,EFLM36Bulk.D003N106.done,True.intro⟩
end EFLM36Bulk.D003N082

namespace EFLM36Bulk.D003N107
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,17,11,10,8,8,8,0,0,0] [3,3,3,0,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N108.done,EFLM36Bulk.D003N109.done,EFLM36Bulk.D003N110.done,EFLM36Bulk.D003N111.done,EFLM36Bulk.D003N112.done,EFLM36Bulk.D003N113.done,True.intro⟩
end EFLM36Bulk.D003N107

namespace EFLM36Bulk.D003N114
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g294,[5,7,9,6,8,0,1,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[5,7,9,6,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[7,5,9,6,8,2,4,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[5,7,9,6,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[7,5,9,6,8,2,3,0,1,4,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[5,7,9,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[7,5,9,6,8,2,4,1,0,3,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[5,7,9,6,8,1,0,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[7,5,9,6,8,4,2,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[5,6,9,8,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[5,6,9,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[5,6,9,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[8,6,9,5,7,0,4,1,3,2,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[5,8,9,6,7,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[7,5,9,8,6,3,0,2,1,4,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[7,0,9,8,6,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[0,7,9,6,8,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[5,8,9,7,6,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[0,7,9,8,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[6,8,9,5,7,1,3,0,4,2,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[5,7,9,8,6,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[7,5,9,6,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[5,7,9,6,8,1,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[7,0,9,6,8,2,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,16,16,10,10,9,9,8,0,0,0] [2,4,4,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N114

namespace EFLM36Bulk.D003N115
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g300,[5,7,9,6,8,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[5,7,9,6,8,0,1,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[7,5,9,6,8,0,2,1,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g301,[5,7,9,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T036.g301,[7,5,9,6,8,0,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[5,6,9,8,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[5,6,9,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T054.g446,[8,0,9,6,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[7,5,9,8,6,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[5,7,9,8,6,2,1,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[5,7,9,8,6,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[7,5,9,6,8,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[7,6,9,8,5,2,1,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[5,7,9,6,8,2,1,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[7,6,9,5,8,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[5,7,9,6,8,2,1,3,0,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false]] 11 [19,16,16,11,10,9,8,8,0,0,0] [2,4,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N115

namespace EFLM36Bulk.D003N116
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g308,[5,7,9,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g332,[5,6,9,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T054.g446,[6,7,9,8,0,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,16,16,11,11,8,8,8,0,0,0] [2,4,4,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N116
