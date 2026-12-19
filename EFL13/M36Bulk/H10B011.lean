module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T079
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
public import EFL13.M36Tree.T088
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T092
public import EFL13.M36Tree.T093
public import EFL13.M36Tree.T094
@[expose] public section

namespace EFLM36Bulk.D002N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T086.g704,[9,10,7,8,4,3,5,1,6,2,0,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,10,7,8,4,3,1,5,6,2,0,11,12]⟩,⟨EFLM36Tree.T086.g703,[9,10,7,8,4,3,1,6,5,2,0,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,7,10,8,3,4,5,1,2,6,0,11,12]⟩,⟨EFLM36Tree.T086.g704,[9,7,10,8,3,4,1,5,2,6,0,11,12]⟩,⟨EFLM36Tree.T086.g703,[9,7,10,8,3,4,1,6,2,5,0,11,12]⟩,⟨EFLM36Tree.T075.g612,[9,6,8,10,0,4,2,3,1,5,7,11,12]⟩,⟨EFLM36Tree.T094.g764,[9,8,10,0,3,4,5,2,1,6,7,11,12]⟩,⟨EFLM36Tree.T094.g764,[9,8,0,10,3,5,4,2,1,7,6,11,12]⟩,⟨EFLM36Tree.T094.g764,[9,0,8,10,5,3,4,2,7,1,6,11,12]⟩,⟨EFLM36Tree.T076.g617,[9,10,6,8,5,1,4,2,3,0,7,11,12]⟩,⟨EFLM36Tree.T076.g617,[9,6,10,8,1,5,4,2,0,3,7,11,12]⟩,⟨EFLM36Tree.T075.g616,[9,8,10,6,4,5,0,1,2,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,true,false,false,false]] 10 [35,22,21,20,20,18,17,16,0,0] [2,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N031

namespace EFLM36Bulk.D002N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g689,[9,7,8,10,3,4,0,1,2,5,6,11,12]⟩,⟨EFLM36Tree.T084.g686,[9,7,8,10,3,4,0,5,2,1,6,11,12]⟩,⟨EFLM36Tree.T076.g617,[9,6,8,10,1,4,5,2,0,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [35,22,21,20,20,19,16,16,0,0] [2,0,0,1,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N032

namespace EFLM36Bulk.D002N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T086.g697,[9,8,7,10,4,2,3,1,0,6,5,11,12]⟩,⟨EFLM36Tree.T085.g694,[9,8,7,10,4,2,3,5,0,1,6,11,12]⟩,⟨EFLM36Tree.T075.g614,[9,8,6,10,4,0,1,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T075.g616,[9,8,6,10,4,0,1,5,2,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,22,21,21,20,18,16,16,0,0] [2,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N033

namespace EFLM36Bulk.D002N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g574,[8,10,7,9,4,0,6,3,5,1,2,11,12]⟩,⟨EFLM36Tree.T071.g581,[8,10,7,9,4,5,0,3,6,1,2,11,12]⟩,⟨EFLM36Tree.T074.g606,[7,10,8,9,1,2,0,4,5,3,6,11,12]⟩,⟨EFLM36Tree.T072.g585,[7,10,8,9,1,2,3,5,6,4,0,11,12]⟩,⟨EFLM36Tree.T070.g575,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,false,true,true,false,false]] 10 [32,20,20,20,19,18,17,17,0,0] [4,1,1,1,0,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N041

namespace EFLM36Bulk.D002N042
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g577,[8,10,7,9,4,5,0,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T071.g584,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [32,20,20,20,19,19,17,16,0,0] [4,1,1,1,0,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N042

namespace EFLM36Bulk.D002N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g586,[8,10,7,9,1,0,6,4,5,2,3,11,12]⟩,⟨EFLM36Tree.T072.g590,[8,10,7,9,1,4,0,5,6,2,3,11,12]⟩,⟨EFLM36Tree.T074.g607,[7,10,8,9,1,2,0,4,5,3,6,11,12]⟩,⟨EFLM36Tree.T069.g563,[7,10,8,9,1,2,3,0,6,4,5,11,12]⟩,⟨EFLM36Tree.T072.g590,[7,10,8,9,1,2,3,5,6,4,0,11,12]⟩,⟨EFLM36Tree.T072.g586,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false]] 10 [32,21,20,20,18,18,17,17,0,0] [4,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N043

namespace EFLM36Bulk.D002N044
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g588,[8,10,7,9,1,4,0,3,5,2,6,11,12]⟩,⟨EFLM36Tree.T070.g569,[7,10,8,9,1,2,3,5,6,4,0,11,12]⟩,⟨EFLM36Tree.T072.g589,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,true,false,false,false]] 10 [32,21,20,20,19,18,17,16,0,0] [4,0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N044

namespace EFLM36Bulk.D002N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g568,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false]] 10 [32,21,20,20,19,19,16,16,0,0] [4,0,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N045

namespace EFLM36Bulk.D002N046
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g591,[8,10,7,9,1,2,0,4,5,3,6,11,12]⟩,⟨EFLM36Tree.T070.g572,[7,10,8,9,1,2,3,5,6,4,0,11,12]⟩,⟨EFLM36Tree.T072.g591,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [32,21,21,20,18,18,17,16,0,0] [4,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N046

namespace EFLM36Bulk.D002N047
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g571,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false]] 10 [32,21,21,20,19,18,16,16,0,0] [4,0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N047

namespace EFLM36Bulk.D002N048
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g573,[7,10,8,9,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [32,21,21,21,18,18,16,16,0,0] [4,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N048

namespace EFLM36Bulk.D002N049
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g716,[8,10,7,9,1,0,5,4,6,2,3,11,12]⟩,⟨EFLM36Tree.T088.g716,[8,10,7,9,0,5,1,4,6,2,3,11,12]⟩,⟨EFLM36Tree.T085.g692,[9,7,10,8,1,0,5,2,3,4,6,11,12]⟩,⟨EFLM36Tree.T085.g692,[9,7,10,8,0,5,1,2,3,4,6,11,12]⟩,⟨EFLM36Tree.T089.g721,[8,10,7,9,4,0,1,5,6,2,3,11,12]⟩,⟨EFLM36Tree.T086.g698,[8,10,7,9,4,0,5,1,6,2,3,11,12]⟩,⟨EFLM36Tree.T094.g763,[8,10,0,9,3,2,1,4,6,5,7,11,12]⟩,⟨EFLM36Tree.T094.g763,[8,10,0,9,3,1,2,4,6,5,7,11,12]⟩,⟨EFLM36Tree.T093.g755,[8,10,0,9,3,1,6,4,2,5,7,11,12]⟩,⟨EFLM36Tree.T085.g693,[9,7,10,8,4,0,1,2,3,5,6,11,12]⟩,⟨EFLM36Tree.T085.g691,[9,7,10,8,4,0,5,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T092.g751,[8,10,0,9,3,4,2,1,6,5,7,11,12]⟩,⟨EFLM36Tree.T093.g758,[8,10,0,9,3,4,1,6,2,5,7,11,12]⟩,⟨EFLM36Tree.T092.g750,[9,7,10,8,3,4,1,2,0,6,5,11,12]⟩,⟨EFLM36Tree.T092.g749,[9,7,10,8,3,4,5,2,0,1,6,11,12]⟩,⟨EFLM36Tree.T079.g645,[9,0,10,8,3,4,5,6,7,1,2,11,12]⟩,⟨EFLM36Tree.T090.g732,[9,0,10,8,2,3,4,5,7,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,false,false,true,true,false,false]] 10 [33,20,20,20,18,18,17,17,0,0] [3,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N049
