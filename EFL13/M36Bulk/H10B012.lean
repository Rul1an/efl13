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
public import EFL13.M36Tree.T092
public import EFL13.M36Tree.T093
public import EFL13.M36Tree.T094
@[expose] public section

namespace EFLM36Bulk.D002N050
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g715,[8,10,7,9,1,0,5,3,4,2,6,11,12]⟩,⟨EFLM36Tree.T088.g715,[8,10,7,9,0,5,1,3,4,2,6,11,12]⟩,⟨EFLM36Tree.T088.g719,[8,10,7,9,4,0,1,3,6,2,5,11,12]⟩,⟨EFLM36Tree.T088.g719,[8,10,7,9,4,1,0,3,6,2,5,11,12]⟩,⟨EFLM36Tree.T086.g701,[8,10,7,9,4,0,5,3,6,2,1,11,12]⟩,⟨EFLM36Tree.T087.g709,[9,7,10,8,4,5,1,3,2,6,0,11,12]⟩,⟨EFLM36Tree.T087.g709,[9,7,10,8,4,1,5,3,2,6,0,11,12]⟩,⟨EFLM36Tree.T087.g708,[9,7,10,8,4,1,6,3,2,5,0,11,12]⟩,⟨EFLM36Tree.T077.g629,[8,10,7,9,4,0,1,3,5,2,6,11,12]⟩,⟨EFLM36Tree.T093.g757,[8,10,0,9,3,4,1,5,2,7,6,11,12]⟩,⟨EFLM36Tree.T093.g753,[9,0,10,8,3,4,1,5,7,6,2,11,12]⟩,⟨EFLM36Tree.T093.g760,[8,10,0,9,3,4,1,5,6,7,2,11,12]⟩,⟨EFLM36Tree.T076.g618,[8,10,7,9,4,5,0,3,1,2,6,11,12]⟩,⟨EFLM36Tree.T076.g619,[9,6,10,8,4,5,2,1,0,3,7,11,12]⟩,⟨EFLM36Tree.T079.g643,[9,6,10,8,3,4,5,1,0,2,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,false,true,false,false,false]] 10 [33,20,20,20,19,18,17,16,0,0] [3,1,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N050

namespace EFLM36Bulk.D002N051
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g717,[8,10,7,9,4,0,1,2,3,5,6,11,12]⟩,⟨EFLM36Tree.T086.g699,[8,10,7,9,4,0,5,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T076.g621,[8,10,7,9,4,5,0,2,3,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [33,20,20,20,19,19,16,16,0,0] [3,1,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N051

namespace EFLM36Bulk.D002N052
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g723,[8,10,7,9,2,0,1,4,6,3,5,11,12]⟩,⟨EFLM36Tree.T089.g723,[8,10,7,9,2,1,0,4,6,3,5,11,12]⟩,⟨EFLM36Tree.T087.g706,[8,10,7,9,2,0,5,4,6,3,1,11,12]⟩,⟨EFLM36Tree.T088.g714,[9,7,10,8,4,5,1,2,3,6,0,11,12]⟩,⟨EFLM36Tree.T088.g714,[9,7,10,8,4,1,5,2,3,6,0,11,12]⟩,⟨EFLM36Tree.T088.g713,[9,7,10,8,4,1,6,2,3,5,0,11,12]⟩,⟨EFLM36Tree.T077.g632,[8,10,7,9,2,0,1,4,5,3,6,11,12]⟩,⟨EFLM36Tree.T087.g707,[8,10,7,9,2,4,0,1,6,3,5,11,12]⟩,⟨EFLM36Tree.T087.g712,[8,10,7,9,2,4,0,5,6,3,1,11,12]⟩,⟨EFLM36Tree.T094.g761,[8,10,7,9,2,3,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T092.g748,[8,10,0,9,5,3,2,4,6,7,1,11,12]⟩,⟨EFLM36Tree.T094.g762,[8,10,7,9,2,3,1,4,6,0,5,11,12]⟩,⟨EFLM36Tree.T077.g627,[8,10,6,9,0,4,2,5,3,1,7,11,12]⟩,⟨EFLM36Tree.T077.g630,[9,6,10,8,5,4,2,0,1,3,7,11,12]⟩,⟨EFLM36Tree.T092.g750,[8,10,7,9,2,3,4,6,5,0,1,11,12]⟩,⟨EFLM36Tree.T092.g750,[8,10,7,9,2,3,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T092.g749,[8,10,7,9,2,3,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T076.g622,[8,10,6,9,0,4,5,2,3,1,7,11,12]⟩,⟨EFLM36Tree.T079.g646,[9,6,10,8,5,3,4,1,0,2,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false]] 10 [33,21,20,20,18,18,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N052

namespace EFLM36Bulk.D002N053
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g722,[8,10,7,9,2,0,1,3,4,5,6,11,12]⟩,⟨EFLM36Tree.T087.g705,[8,10,7,9,2,0,5,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T087.g709,[8,10,7,9,2,4,0,3,6,5,1,11,12]⟩,⟨EFLM36Tree.T087.g708,[8,10,7,9,2,4,0,3,5,1,6,11,12]⟩,⟨EFLM36Tree.T077.g626,[8,10,6,9,0,4,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T076.g619,[8,10,6,9,0,4,5,1,3,2,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [33,21,20,20,19,18,16,16,0,0] [3,0,1,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N053

namespace EFLM36Bulk.D002N054
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g714,[8,10,7,9,2,3,0,4,6,5,1,11,12]⟩,⟨EFLM36Tree.T088.g713,[8,10,7,9,2,3,0,4,5,1,6,11,12]⟩,⟨EFLM36Tree.T078.g633,[8,10,6,9,0,1,2,4,5,3,7,11,12]⟩,⟨EFLM36Tree.T085.g693,[8,10,7,9,2,3,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T085.g691,[8,10,7,9,2,3,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T077.g630,[8,10,6,9,0,1,4,5,3,2,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [33,21,21,20,18,18,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N054

namespace EFLM36Bulk.D002N056
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g575,[8,10,7,9,4,0,6,5,1,2,3,11,12]⟩,⟨EFLM36Tree.T072.g585,[8,10,7,9,5,4,0,6,1,2,3,11,12]⟩,⟨EFLM36Tree.T074.g606,[8,10,7,9,4,3,6,5,1,2,0,11,12]⟩,⟨EFLM36Tree.T071.g581,[7,10,8,9,3,1,2,6,4,5,0,11,12]⟩,⟨EFLM36Tree.T070.g574,[7,10,8,9,3,1,2,5,4,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [32,22,20,20,18,17,17,17,0,0] [4,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N056

namespace EFLM36Bulk.D002N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g580,[8,10,7,9,5,4,0,3,1,2,6,11,12]⟩,⟨EFLM36Tree.T071.g580,[7,10,8,9,3,1,2,5,4,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [32,22,20,20,19,17,17,16,0,0] [4,0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N057

namespace EFLM36Bulk.D002N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g589,[8,10,7,9,4,1,0,5,2,3,6,11,12]⟩,⟨EFLM36Tree.T070.g569,[8,10,7,9,5,1,4,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T072.g588,[7,10,8,9,3,1,2,5,4,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [32,22,21,20,18,17,17,16,0,0] [4,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N058

namespace EFLM36Bulk.D002N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g566,[7,10,8,9,3,1,2,5,4,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [32,22,21,20,19,17,16,16,0,0] [4,0,0,1,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N059

namespace EFLM36Bulk.D002N060
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g571,[8,10,7,9,4,1,2,5,3,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [32,22,21,21,18,17,16,16,0,0] [4,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N060

namespace EFLM36Bulk.D002N061
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [32,22,21,21,19,16,16,16,0,0] [4,0,0,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N061

namespace EFLM36Bulk.D002N062
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g720,[8,10,7,9,4,0,1,6,2,3,5,11,12]⟩,⟨EFLM36Tree.T088.g720,[8,10,7,9,4,1,0,6,2,3,5,11,12]⟩,⟨EFLM36Tree.T086.g702,[8,10,7,9,4,0,5,6,2,3,1,11,12]⟩,⟨EFLM36Tree.T087.g711,[9,7,10,8,3,5,1,2,4,6,0,11,12]⟩,⟨EFLM36Tree.T087.g711,[9,7,10,8,3,1,5,2,4,6,0,11,12]⟩,⟨EFLM36Tree.T087.g710,[9,7,10,8,3,1,6,2,4,5,0,11,12]⟩,⟨EFLM36Tree.T077.g631,[8,10,7,9,4,0,1,5,2,3,6,11,12]⟩,⟨EFLM36Tree.T093.g756,[8,10,0,9,4,3,1,2,5,7,6,11,12]⟩,⟨EFLM36Tree.T092.g752,[8,10,0,9,4,3,2,6,5,7,1,11,12]⟩,⟨EFLM36Tree.T093.g759,[8,10,0,9,4,3,1,6,5,7,2,11,12]⟩,⟨EFLM36Tree.T076.g620,[8,10,7,9,5,4,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T087.g707,[9,7,10,8,3,4,5,2,1,6,0,11,12]⟩,⟨EFLM36Tree.T087.g712,[9,7,10,8,3,4,1,2,6,5,0,11,12]⟩,⟨EFLM36Tree.T076.g624,[9,6,10,8,1,4,2,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T092.g751,[9,0,10,8,5,3,4,7,1,6,2,11,12]⟩,⟨EFLM36Tree.T093.g758,[9,0,10,8,5,3,4,7,2,6,1,11,12]⟩,⟨EFLM36Tree.T079.g644,[9,6,10,8,1,3,4,0,5,2,7,11,12]⟩,⟨EFLM36Tree.T076.g622,[9,6,10,8,1,4,5,0,2,3,7,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [33,22,20,20,18,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N062
