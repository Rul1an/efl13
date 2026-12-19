module
public import EFL13.M36Bulk.H09B031
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T023
public import EFL13.M36Tree.T024
public import EFL13.M36Tree.T025
public import EFL13.M36Tree.T026
public import EFL13.M36Tree.T027
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T078
public import EFL13.M36Tree.T079
public import EFL13.M36Tree.T083
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T091
public import EFL13.M36Tree.T092
public import EFL13.M36Tree.T093
@[expose] public section

namespace EFLM36Bulk.D008N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T075.g611,[10,6,9,2,4,5,3,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T075.g611,[10,6,9,2,4,3,5,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T090.g733,[10,8,9,2,5,1,6,3,4,7,0,11,12]⟩,⟨EFLM36Tree.T075.g611,[10,6,9,2,3,4,5,0,1,7,8,11,12]⟩,⟨EFLM36Tree.T090.g733,[10,8,9,2,1,6,5,3,4,7,0,11,12]⟩,⟨EFLM36Tree.T090.g733,[10,8,9,1,6,2,5,3,4,7,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [20,20,20,20,19,19,16,16,0,0] [1,1,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N043

namespace EFLM36Bulk.D008N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,false,false,false]] 10 [21,20,20,20,18,18,17,16,0,0] [0,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N045.done,True.intro⟩
end EFLM36Bulk.D008N044

namespace EFLM36Bulk.D008N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T075.g610,[10,9,6,1,3,4,5,0,2,7,8,11,12]⟩,⟨EFLM36Tree.T075.g610,[10,9,6,1,4,3,5,0,2,8,7,11,12]⟩,⟨EFLM36Tree.T091.g737,[10,9,8,4,2,5,6,3,1,7,0,11,12]⟩,⟨EFLM36Tree.T075.g610,[10,9,6,1,4,5,3,0,2,8,7,11,12]⟩,⟨EFLM36Tree.T091.g737,[10,9,8,4,2,6,5,3,1,7,0,11,12]⟩,⟨EFLM36Tree.T090.g735,[10,9,8,4,5,1,6,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T091.g737,[10,9,8,4,6,2,5,3,1,7,0,11,12]⟩,⟨EFLM36Tree.T090.g735,[10,9,8,4,1,6,5,3,2,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [21,20,20,20,19,18,16,16,0,0] [0,1,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N050

namespace EFLM36Bulk.D008N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T074.g608,[10,9,6,0,1,3,5,4,2,7,8,11,12]⟩,⟨EFLM36Tree.T074.g608,[10,9,6,0,1,3,5,2,4,7,8,11,12]⟩,⟨EFLM36Tree.T090.g736,[10,9,8,3,4,2,5,1,6,7,0,11,12]⟩,⟨EFLM36Tree.T075.g609,[10,9,6,0,1,4,5,2,3,8,7,11,12]⟩,⟨EFLM36Tree.T091.g738,[10,9,8,3,4,5,6,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T091.g738,[10,9,8,3,4,6,5,1,2,0,7,11,12]⟩,⟨EFLM36Tree.T090.g734,[10,9,8,3,4,1,6,2,5,7,0,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [21,21,20,20,18,18,16,16,0,0] [0,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N051

namespace EFLM36Bulk.D008N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T092.g745,[10,0,9,5,3,4,6,7,1,2,8,11,12]⟩,⟨EFLM36Tree.T091.g742,[10,0,9,5,3,4,2,7,1,6,8,11,12]⟩,⟨EFLM36Tree.T092.g745,[10,0,9,5,3,6,4,7,1,2,8,11,12]⟩,⟨EFLM36Tree.T084.g684,[10,7,9,3,4,5,6,2,0,1,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,0,9,5,4,6,2,7,1,3,8,11,12]⟩,⟨EFLM36Tree.T091.g742,[10,0,9,5,3,2,4,7,1,6,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,0,9,5,4,2,6,7,1,3,8,11,12]⟩,⟨EFLM36Tree.T083.g679,[10,7,9,3,4,1,6,2,0,5,8,11,12]⟩,⟨EFLM36Tree.T091.g741,[10,0,9,5,4,1,6,7,2,3,8,11,12]⟩,⟨EFLM36Tree.T092.g745,[10,0,9,5,6,3,4,7,1,2,8,11,12]⟩,⟨EFLM36Tree.T084.g684,[10,7,9,3,5,4,6,2,0,1,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,0,9,5,6,4,2,7,1,3,8,11,12]⟩,⟨EFLM36Tree.T084.g684,[10,7,9,3,5,6,4,2,0,1,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,0,9,5,6,2,4,7,1,3,8,11,12]⟩,⟨EFLM36Tree.T083.g680,[10,7,9,3,5,1,6,2,0,4,8,11,12]⟩,⟨EFLM36Tree.T091.g742,[10,0,9,5,2,3,4,7,1,6,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,0,9,5,2,4,6,7,1,3,8,11,12]⟩,⟨EFLM36Tree.T091.g744,[10,0,9,5,2,6,4,7,1,3,8,11,12]⟩,⟨EFLM36Tree.T091.g739,[10,0,9,5,2,1,6,7,3,4,8,11,12]⟩,⟨EFLM36Tree.T083.g679,[10,7,9,3,1,6,4,2,0,5,8,11,12]⟩,⟨EFLM36Tree.T091.g741,[10,0,9,5,1,6,4,7,2,3,8,11,12]⟩,⟨EFLM36Tree.T083.g680,[10,7,9,3,1,6,5,2,0,4,8,11,12]⟩,⟨EFLM36Tree.T091.g739,[10,0,9,5,1,6,2,7,3,4,8,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [22,20,20,20,18,17,17,16,0,0] [0,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N053

namespace EFLM36Bulk.D008N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T075.g610,[10,6,9,1,3,4,5,0,2,7,8,11,12]⟩,⟨EFLM36Tree.T075.g610,[10,6,9,1,4,3,5,0,2,8,7,11,12]⟩,⟨EFLM36Tree.T091.g737,[10,8,9,4,2,5,6,3,1,7,0,11,12]⟩,⟨EFLM36Tree.T075.g610,[10,6,9,1,4,5,3,0,2,8,7,11,12]⟩,⟨EFLM36Tree.T091.g737,[10,8,9,4,2,6,5,3,1,7,0,11,12]⟩,⟨EFLM36Tree.T090.g735,[10,8,9,4,5,1,6,3,2,0,7,11,12]⟩,⟨EFLM36Tree.T091.g737,[10,8,9,4,6,2,5,3,1,7,0,11,12]⟩,⟨EFLM36Tree.T090.g735,[10,8,9,4,1,6,5,3,2,0,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [22,20,20,20,19,17,16,16,0,0] [0,1,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N054

namespace EFLM36Bulk.D008N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T078.g640,[10,6,9,1,5,4,2,0,3,8,7,11,12]⟩,⟨EFLM36Tree.T078.g640,[10,6,9,1,5,2,4,0,3,7,8,11,12]⟩,⟨EFLM36Tree.T093.g754,[10,0,9,5,4,3,6,7,2,8,1,11,12]⟩,⟨EFLM36Tree.T079.g641,[10,6,9,1,5,3,4,0,2,8,7,11,12]⟩,⟨EFLM36Tree.T092.g747,[10,0,9,5,4,3,6,7,1,8,2,11,12]⟩,⟨EFLM36Tree.T092.g747,[10,9,0,4,5,3,6,1,7,8,2,11,12]⟩,⟨EFLM36Tree.T092.g747,[10,0,9,5,4,6,3,7,1,8,2,11,12]⟩,⟨EFLM36Tree.T092.g747,[10,9,0,4,5,6,3,1,7,8,2,11,12]⟩,⟨EFLM36Tree.T092.g746,[10,9,0,4,5,1,6,3,7,8,2,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [22,21,20,20,18,17,16,16,0,0] [0,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N055

namespace EFLM36Bulk.D008N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T078.g639,[10,8,9,4,5,1,2,3,6,7,0,11,12]⟩,⟨EFLM36Tree.T090.g730,[10,8,9,3,4,1,6,2,0,5,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [22,21,20,20,19,16,16,16,0,0] [0,0,1,1,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N056

namespace EFLM36Bulk.D008N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T079.g642,[10,9,8,5,3,4,2,1,7,6,0,11,12]⟩,⟨EFLM36Tree.T090.g731,[10,9,8,4,2,3,6,1,0,5,7,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [22,21,21,20,18,16,16,16,0,0] [0,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D008N057

namespace EFLM36Bulk.D009N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T025.g212,[9,0,7,8,3,4,1,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T027.g223,[9,0,7,8,2,3,4,6,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [34,20,20,20,20,19,17,0,0,0] [3,1,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N014

namespace EFLM36Bulk.D009N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T026.g216,[9,0,7,8,3,4,1,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T023.g195,[9,0,7,8,3,4,5,1,6,2,10,11,12]⟩,⟨EFLM36Tree.T027.g225,[9,0,7,8,2,3,4,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T024.g200,[9,0,7,8,2,3,4,5,6,1,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,false,true,false,false,false]] 10 [34,21,20,20,20,18,17,0,0,0] [3,0,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N015

namespace EFLM36Bulk.D009N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T025.g213,[9,0,7,8,2,3,4,6,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [34,21,20,20,20,19,16,0,0,0] [3,0,1,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N016
