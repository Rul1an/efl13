module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T077
public import EFL13.M36Tree.T078
public import EFL13.M36Tree.T079
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
public import EFL13.M36Tree.T087
public import EFL13.M36Tree.T088
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T090
public import EFL13.M36Tree.T092
public import EFL13.M36Tree.T093
public import EFL13.M36Tree.T094
@[expose] public section

namespace EFLM36Bulk.D002N108
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g573,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [32,20,20,19,19,19,16,16,0,0] [4,1,1,0,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N108

namespace EFLM36Bulk.D002N109
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g581,[10,8,7,9,3,6,4,5,0,1,2,11,12]⟩,⟨EFLM36Tree.T072.g585,[10,7,8,9,5,6,1,2,3,4,0,11,12]⟩,⟨EFLM36Tree.T070.g574,[10,8,7,9,3,5,4,0,6,1,2,11,12]⟩,⟨EFLM36Tree.T074.g606,[10,7,8,9,4,5,1,2,0,3,6,11,12]⟩,⟨EFLM36Tree.T070.g575,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false]] 10 [32,21,20,18,18,18,17,17,0,0] [4,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N109

namespace EFLM36Bulk.D002N110
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g569,[10,7,8,9,5,6,1,2,3,4,0,11,12]⟩,⟨EFLM36Tree.T072.g588,[10,8,7,9,3,5,1,4,0,2,6,11,12]⟩,⟨EFLM36Tree.T072.g589,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,true,false,false,true,false,false,false]] 10 [32,21,20,19,18,18,17,16,0,0] [4,0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N110

namespace EFLM36Bulk.D002N111
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g571,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [32,21,20,19,19,18,16,16,0,0] [4,0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N111

namespace EFLM36Bulk.D002N112
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g577,[10,8,7,9,2,3,4,5,0,1,6,11,12]⟩,⟨EFLM36Tree.T071.g584,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [32,21,21,18,18,18,17,16,0,0] [4,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N112

namespace EFLM36Bulk.D002N113
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g568,[10,7,8,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [32,21,21,19,18,18,16,16,0,0] [4,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N113

namespace EFLM36Bulk.D002N114
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g721,[10,8,7,9,5,6,4,0,1,2,3,11,12]⟩,⟨EFLM36Tree.T086.g698,[10,8,7,9,1,6,4,0,5,2,3,11,12]⟩,⟨EFLM36Tree.T093.g758,[10,8,0,9,2,6,3,4,1,5,7,11,12]⟩,⟨EFLM36Tree.T093.g758,[10,8,0,9,6,2,3,4,1,5,7,11,12]⟩,⟨EFLM36Tree.T092.g751,[10,8,0,9,1,6,3,4,2,5,7,11,12]⟩,⟨EFLM36Tree.T079.g645,[0,9,10,8,6,7,3,4,5,1,2,11,12]⟩,⟨EFLM36Tree.T090.g732,[0,9,10,8,5,7,2,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T088.g716,[10,8,7,9,4,6,1,0,5,2,3,11,12]⟩,⟨EFLM36Tree.T093.g755,[10,8,0,9,4,2,3,1,6,5,7,11,12]⟩,⟨EFLM36Tree.T094.g763,[10,8,0,9,4,6,3,1,2,5,7,11,12]⟩,⟨EFLM36Tree.T092.g750,[7,9,10,8,2,0,3,4,1,5,6,11,12]⟩,⟨EFLM36Tree.T092.g749,[7,9,10,8,2,0,3,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T085.g692,[7,9,10,8,2,3,1,0,5,4,6,11,12]⟩,⟨EFLM36Tree.T085.g692,[7,9,10,8,2,3,0,5,1,4,6,11,12]⟩,⟨EFLM36Tree.T085.g693,[7,9,10,8,2,3,4,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T085.g691,[7,9,10,8,2,3,4,0,5,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,false,false,false,true,true,false,false]] 10 [33,20,20,18,18,18,17,17,0,0] [3,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N114

namespace EFLM36Bulk.D002N115
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T087.g712,[10,8,7,9,6,5,2,4,0,3,1,11,12]⟩,⟨EFLM36Tree.T087.g712,[10,8,7,9,5,6,2,4,0,3,1,11,12]⟩,⟨EFLM36Tree.T087.g707,[10,8,7,9,1,6,2,4,0,3,5,11,12]⟩,⟨EFLM36Tree.T092.g750,[10,8,7,9,6,5,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T092.g750,[10,8,7,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T092.g749,[10,8,7,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T076.g622,[10,8,6,9,2,3,0,4,5,1,7,11,12]⟩,⟨EFLM36Tree.T087.g706,[10,8,7,9,4,6,2,0,5,3,1,11,12]⟩,⟨EFLM36Tree.T089.g723,[10,8,7,9,4,6,2,1,0,3,5,11,12]⟩,⟨EFLM36Tree.T092.g748,[10,8,0,9,4,6,5,3,2,7,1,11,12]⟩,⟨EFLM36Tree.T094.g761,[10,8,7,9,4,5,2,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T094.g762,[10,8,7,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g627,[10,8,6,9,5,3,0,4,2,1,7,11,12]⟩,⟨EFLM36Tree.T079.g646,[6,9,10,8,1,0,5,3,4,2,7,11,12]⟩,⟨EFLM36Tree.T088.g714,[7,9,10,8,2,3,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T088.g714,[7,9,10,8,2,3,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T088.g713,[7,9,10,8,2,3,4,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T077.g632,[10,8,7,9,4,5,2,0,1,3,6,11,12]⟩,⟨EFLM36Tree.T077.g630,[6,9,10,8,0,1,5,4,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,false,false,true,false,false,false]] 10 [33,20,20,19,18,18,17,16,0,0] [3,1,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N115

namespace EFLM36Bulk.D002N116
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g693,[10,8,7,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T085.g691,[10,8,7,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T088.g714,[10,8,7,9,4,6,2,3,0,1,5,11,12]⟩,⟨EFLM36Tree.T088.g713,[10,8,7,9,4,5,2,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T077.g630,[10,8,6,9,5,3,0,1,4,2,7,11,12]⟩,⟨EFLM36Tree.T078.g633,[10,8,6,9,4,5,0,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [33,20,20,19,19,18,16,16,0,0] [3,1,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N116

namespace EFLM36Bulk.D002N117
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T086.g701,[10,8,7,9,3,6,4,0,5,2,1,11,12]⟩,⟨EFLM36Tree.T088.g719,[10,8,7,9,3,6,4,1,0,2,5,11,12]⟩,⟨EFLM36Tree.T093.g753,[0,9,10,8,5,7,3,4,1,6,2,11,12]⟩,⟨EFLM36Tree.T093.g757,[10,8,0,9,5,2,3,4,1,7,6,11,12]⟩,⟨EFLM36Tree.T093.g760,[10,8,0,9,5,6,3,4,1,7,2,11,12]⟩,⟨EFLM36Tree.T076.g618,[10,8,7,9,3,1,4,5,0,2,6,11,12]⟩,⟨EFLM36Tree.T079.g643,[6,9,10,8,1,0,3,4,5,2,7,11,12]⟩,⟨EFLM36Tree.T088.g715,[10,8,7,9,3,4,1,0,5,2,6,11,12]⟩,⟨EFLM36Tree.T088.g715,[10,8,7,9,3,4,0,5,1,2,6,11,12]⟩,⟨EFLM36Tree.T087.g709,[7,9,10,8,3,2,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T087.g709,[7,9,10,8,3,2,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T087.g708,[7,9,10,8,3,2,4,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T077.g629,[10,8,7,9,3,5,4,0,1,2,6,11,12]⟩,⟨EFLM36Tree.T076.g619,[6,9,10,8,1,0,4,5,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false]] 10 [33,21,20,18,18,18,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N117

namespace EFLM36Bulk.D002N118
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T087.g709,[10,8,7,9,3,6,2,4,0,1,5,11,12]⟩,⟨EFLM36Tree.T087.g708,[10,8,7,9,3,5,2,4,0,1,6,11,12]⟩,⟨EFLM36Tree.T076.g619,[10,8,6,9,1,3,0,4,5,2,7,11,12]⟩,⟨EFLM36Tree.T089.g722,[10,8,7,9,3,4,2,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T087.g705,[10,8,7,9,3,4,2,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T077.g626,[10,8,6,9,1,5,0,4,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [33,21,20,19,18,18,16,16,0,0] [3,0,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N118

namespace EFLM36Bulk.D002N119
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g717,[10,8,7,9,2,3,4,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T086.g699,[10,8,7,9,2,3,4,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T076.g621,[10,8,7,9,2,3,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [33,21,21,18,18,18,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N119
