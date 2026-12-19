module
public import EFL13.M36Bulk.H10B053
public import EFL13.M36Bulk.H10B054
public import EFL13.M36Bulk.H10B055
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T022
public import EFL13.M36Tree.T023
public import EFL13.M36Tree.T024
public import EFL13.M36Tree.T027
public import EFL13.M36Tree.T028
public import EFL13.M36Tree.T030
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T034
public import EFL13.M36Tree.T065
public import EFL13.M36Tree.T066
public import EFL13.M36Tree.T067
public import EFL13.M36Tree.T068
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T073
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T079
public import EFL13.M36Tree.T080
public import EFL13.M36Tree.T081
public import EFL13.M36Tree.T082
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T091
@[expose] public section

namespace EFLM36Bulk.D008N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T081.g658,[10,8,9,3,4,5,6,7,0,1,2,11,12]⟩,⟨EFLM36Tree.T080.g656,[10,8,9,3,4,6,2,7,1,0,5,11,12]⟩,⟨EFLM36Tree.T080.g656,[10,8,9,3,4,2,7,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T066.g537,[10,7,9,1,2,5,3,4,0,6,8,11,12]⟩,⟨EFLM36Tree.T066.g538,[10,7,9,1,2,5,4,6,0,3,8,11,12]⟩,⟨EFLM36Tree.T066.g538,[10,7,9,1,2,5,6,4,0,3,8,11,12]⟩,⟨EFLM36Tree.T065.g534,[10,7,9,1,2,5,0,6,3,4,8,11,12]⟩,⟨EFLM36Tree.T073.g596,[10,8,9,2,3,4,5,6,1,0,7,11,12]⟩,⟨EFLM36Tree.T072.g592,[10,8,9,1,2,3,4,5,0,6,7,11,12]⟩]
theorem done : Node [[true,false,true,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,11,11,10,10,10,8,8,8,0,0] [3,0,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N015

namespace EFLM36Bulk.D008N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [18,10,10,10,10,9,9,9,8,0,0] [3,1,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,true,false,false],[false,false,false,false,true,true,true,false,false,false],[true,false,false,false,true,false,false,true,false,false],[true,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N018.done,EFLM36Bulk.D008N019.done,EFLM36Bulk.D008N020.done,EFLM36Bulk.D008N021.done,EFLM36Bulk.D008N022.done,EFLM36Bulk.D008N023.done,EFLM36Bulk.D008N024.done,True.intro⟩
end EFLM36Bulk.D008N017

namespace EFLM36Bulk.D008N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false]] 11 [18,11,10,10,10,9,9,8,8,0,0] [3,0,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,true,true,false,false],[false,false,false,false,true,true,true,false,false,false],[false,true,false,false,false,false,true,true,false,false],[false,true,false,false,true,false,true,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N026.done,EFLM36Bulk.D008N027.done,EFLM36Bulk.D008N028.done,EFLM36Bulk.D008N029.done,EFLM36Bulk.D008N030.done,EFLM36Bulk.D008N031.done,EFLM36Bulk.D008N032.done,EFLM36Bulk.D008N033.done,True.intro⟩
end EFLM36Bulk.D008N025

namespace EFLM36Bulk.D008N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T082.g672,[10,8,9,3,4,6,7,0,1,2,5,11,12]⟩,⟨EFLM36Tree.T082.g671,[10,8,9,3,4,7,5,0,2,1,6,11,12]⟩,⟨EFLM36Tree.T082.g671,[10,8,9,3,4,5,7,0,2,1,6,11,12]⟩,⟨EFLM36Tree.T082.g667,[10,8,9,3,4,2,7,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T066.g543,[10,8,9,4,5,1,2,3,0,6,7,11,12]⟩,⟨EFLM36Tree.T067.g546,[10,8,9,4,5,2,6,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T067.g546,[10,8,9,4,5,6,2,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T066.g542,[10,8,9,4,5,0,6,3,1,2,7,11,12]⟩,⟨EFLM36Tree.T068.g554,[10,8,9,3,4,5,2,1,0,6,7,11,12]⟩,⟨EFLM36Tree.T068.g559,[10,8,9,3,4,5,2,0,6,1,7,11,12]⟩,⟨EFLM36Tree.T068.g556,[10,8,9,3,4,5,6,1,0,2,7,11,12]⟩,⟨EFLM36Tree.T068.g560,[10,8,9,3,4,5,6,0,1,2,7,11,12]⟩,⟨EFLM36Tree.T074.g602,[10,8,9,3,4,5,6,2,1,0,7,11,12]⟩,⟨EFLM36Tree.T074.g605,[10,8,9,2,3,4,5,1,6,7,0,11,12]⟩,⟨EFLM36Tree.T073.g594,[10,8,9,2,3,4,5,1,0,6,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false]] 11 [18,11,11,10,10,9,8,8,8,0,0] [3,0,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N034

namespace EFLM36Bulk.D008N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T067.g545,[10,8,9,3,4,5,2,1,0,6,7,11,12]⟩,⟨EFLM36Tree.T067.g545,[10,8,9,3,4,5,2,0,6,1,7,11,12]⟩,⟨EFLM36Tree.T067.g547,[10,8,9,3,4,5,6,0,1,2,7,11,12]⟩,⟨EFLM36Tree.T074.g601,[10,8,9,2,3,4,5,1,6,7,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,11,11,11,10,8,8,8,8,0,0] [3,0,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N035

namespace EFLM36Bulk.D008N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,10,10,10,10,9,9,8,8,0,0] [2,1,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,false,false],[false,false,false,false,true,false,true,false,false,false],[false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N037.done,EFLM36Bulk.D008N038.done,EFLM36Bulk.D008N043.done,EFLM36Bulk.D008N044.done,EFLM36Bulk.D008N050.done,EFLM36Bulk.D008N051.done,True.intro⟩
end EFLM36Bulk.D008N036

namespace EFLM36Bulk.D008N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,11,10,10,10,9,8,8,8,0,0] [2,0,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N053.done,EFLM36Bulk.D008N054.done,EFLM36Bulk.D008N055.done,EFLM36Bulk.D008N056.done,EFLM36Bulk.D008N057.done,True.intro⟩
end EFLM36Bulk.D008N052

namespace EFLM36Bulk.D008N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T074.g608,[10,6,9,0,1,3,5,4,2,7,8,11,12]⟩,⟨EFLM36Tree.T074.g608,[10,6,9,0,1,3,5,2,4,7,8,11,12]⟩,⟨EFLM36Tree.T090.g736,[10,8,9,3,4,2,5,1,6,7,0,11,12]⟩,⟨EFLM36Tree.T075.g609,[10,6,9,0,1,4,5,2,3,8,7,11,12]⟩,⟨EFLM36Tree.T091.g738,[10,8,9,3,4,5,6,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T091.g738,[10,8,9,3,4,6,5,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T090.g734,[10,8,9,3,4,1,6,2,5,7,0,11,12]⟩,⟨EFLM36Tree.T079.g642,[10,8,9,3,4,5,2,1,7,6,0,11,12]⟩,⟨EFLM36Tree.T090.g731,[10,8,9,2,3,4,6,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T079.g647,[10,8,9,2,3,4,5,0,6,7,1,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,11,11,10,10,8,8,8,8,0,0] [2,0,0,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N058

namespace EFLM36Bulk.D009N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T024.g199,[9,7,6,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T023.g192,[9,7,6,8,3,1,4,5,0,2,10,11,12]⟩,⟨EFLM36Tree.T022.g185,[9,7,6,8,4,0,1,5,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[false,false,true,false,false,false,true,true,false,false,false]] 11 [18,16,11,10,10,10,9,9,0,0,0] [3,4,0,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N004

namespace EFLM36Bulk.D009N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T023.g193,[9,7,6,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T022.g187,[9,7,6,8,3,4,1,5,2,0,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[false,false,true,true,false,false,true,false,false,false,false]] 11 [18,16,11,11,10,10,9,8,0,0,0] [3,4,0,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N005

namespace EFLM36Bulk.D009N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T022.g188,[9,7,6,8,2,3,4,5,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,16,11,11,11,10,8,8,0,0,0] [3,4,0,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N006

namespace EFLM36Bulk.D009N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T024.g199,[9,6,7,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T023.g193,[9,6,7,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T022.g188,[9,6,7,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T030.g249,[9,1,2,8,3,4,0,5,6,7,10,11,12]⟩,⟨EFLM36Tree.T028.g235,[9,6,7,8,3,4,0,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T034.g282,[9,1,0,8,5,3,4,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T027.g228,[9,6,7,8,3,4,0,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T033.g274,[9,0,7,8,2,3,4,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T033.g272,[9,0,7,8,1,2,3,4,5,6,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[false,true,false,false,false,false,true,true,false,false,false]] 11 [18,17,10,10,10,10,9,9,0,0,0] [3,3,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N007
