module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T077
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

namespace EFLM36Bulk.D002N121
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T072.g585,[10,8,7,9,5,6,4,0,1,2,3,11,12]⟩,⟨EFLM36Tree.T071.g581,[10,7,8,9,3,6,1,2,4,5,0,11,12]⟩,⟨EFLM36Tree.T070.g575,[10,8,7,9,4,5,0,6,1,2,3,11,12]⟩,⟨EFLM36Tree.T074.g606,[10,8,7,9,4,5,3,6,1,2,0,11,12]⟩,⟨EFLM36Tree.T070.g574,[10,7,8,9,3,5,1,2,4,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [32,22,20,18,18,17,17,17,0,0] [4,0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N121

namespace EFLM36Bulk.D002N122
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g569,[10,8,7,9,5,6,1,4,2,3,0,11,12]⟩,⟨EFLM36Tree.T072.g589,[10,8,7,9,4,5,1,0,2,3,6,11,12]⟩,⟨EFLM36Tree.T072.g588,[10,7,8,9,3,5,1,2,4,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false]] 10 [32,22,20,19,18,17,17,16,0,0] [4,0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N122

namespace EFLM36Bulk.D002N123
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g571,[10,8,7,9,4,5,1,2,3,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [32,22,20,19,19,17,16,16,0,0] [4,0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N123

namespace EFLM36Bulk.D002N124
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g580,[10,8,7,9,5,3,4,0,1,2,6,11,12]⟩,⟨EFLM36Tree.T071.g580,[10,7,8,9,3,5,1,2,4,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [32,22,21,18,18,17,17,16,0,0] [4,0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N124

namespace EFLM36Bulk.D002N125
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T069.g566,[10,7,8,9,3,5,1,2,4,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [32,22,21,19,18,17,16,16,0,0] [4,0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N125

namespace EFLM36Bulk.D002N126
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [32,22,21,19,19,16,16,16,0,0] [4,0,0,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N126

namespace EFLM36Bulk.D002N127
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T086.g702,[10,8,7,9,4,6,0,5,2,3,1,11,12]⟩,⟨EFLM36Tree.T088.g720,[10,8,7,9,4,6,1,0,2,3,5,11,12]⟩,⟨EFLM36Tree.T092.g752,[10,8,0,9,4,6,3,2,5,7,1,11,12]⟩,⟨EFLM36Tree.T093.g756,[10,8,0,9,4,2,3,1,5,7,6,11,12]⟩,⟨EFLM36Tree.T093.g759,[10,8,0,9,4,6,3,1,5,7,2,11,12]⟩,⟨EFLM36Tree.T076.g620,[10,8,7,9,5,1,4,0,2,3,6,11,12]⟩,⟨EFLM36Tree.T092.g751,[0,9,10,8,5,7,3,4,1,6,2,11,12]⟩,⟨EFLM36Tree.T093.g758,[0,9,10,8,5,7,3,4,2,6,1,11,12]⟩,⟨EFLM36Tree.T079.g644,[6,9,10,8,1,0,3,4,5,2,7,11,12]⟩,⟨EFLM36Tree.T087.g711,[7,9,10,8,3,2,5,1,4,6,0,11,12]⟩,⟨EFLM36Tree.T087.g711,[7,9,10,8,3,2,1,5,4,6,0,11,12]⟩,⟨EFLM36Tree.T087.g710,[7,9,10,8,3,2,1,6,4,5,0,11,12]⟩,⟨EFLM36Tree.T077.g631,[10,8,7,9,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T087.g707,[7,9,10,8,3,2,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T087.g712,[7,9,10,8,3,2,4,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T076.g624,[6,9,10,8,1,0,4,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T076.g622,[6,9,10,8,1,0,4,5,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [33,22,20,18,18,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N127

namespace EFLM36Bulk.D002N128
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T087.g711,[10,8,7,9,4,6,2,0,3,1,5,11,12]⟩,⟨EFLM36Tree.T087.g710,[10,8,7,9,4,5,2,0,3,1,6,11,12]⟩,⟨EFLM36Tree.T094.g763,[0,9,10,8,5,7,4,3,6,2,1,11,12]⟩,⟨EFLM36Tree.T093.g755,[0,9,10,8,5,7,4,3,2,1,6,11,12]⟩,⟨EFLM36Tree.T076.g624,[10,8,6,9,5,3,0,4,1,2,7,11,12]⟩,⟨EFLM36Tree.T089.g723,[7,9,10,8,3,2,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T087.g706,[7,9,10,8,3,2,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T077.g628,[10,8,6,9,4,5,0,2,1,3,7,11,12]⟩,⟨EFLM36Tree.T077.g627,[6,9,10,8,1,0,5,4,3,2,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [33,22,20,19,18,17,16,16,0,0] [3,0,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N128

namespace EFLM36Bulk.D002N129
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g692,[10,8,7,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g632,[7,9,10,8,3,2,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [33,22,20,19,19,16,16,16,0,0] [3,0,1,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N129

namespace EFLM36Bulk.D002N130
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g718,[10,8,7,9,4,3,0,1,2,5,6,11,12]⟩,⟨EFLM36Tree.T086.g700,[10,8,7,9,4,3,0,5,2,1,6,11,12]⟩,⟨EFLM36Tree.T088.g719,[7,9,10,8,2,3,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T086.g701,[7,9,10,8,2,3,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T076.g623,[10,8,7,9,5,3,4,0,2,1,6,11,12]⟩,⟨EFLM36Tree.T076.g618,[7,9,10,8,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [33,22,21,18,18,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N130

namespace EFLM36Bulk.D002N131
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g715,[7,9,10,8,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g629,[7,9,10,8,2,3,5,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [33,22,21,19,18,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N131

namespace EFLM36Bulk.D002N134
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T079.g645,[0,10,9,8,6,7,1,2,3,4,5,11,12]⟩,⟨EFLM36Tree.T090.g732,[0,10,9,8,5,7,1,6,2,3,4,11,12]⟩,⟨EFLM36Tree.T093.g758,[10,0,8,9,6,2,5,7,3,4,1,11,12]⟩,⟨EFLM36Tree.T093.g758,[10,0,8,9,2,6,5,7,3,4,1,11,12]⟩,⟨EFLM36Tree.T092.g751,[10,0,8,9,1,6,5,7,3,4,2,11,12]⟩,⟨EFLM36Tree.T089.g721,[10,7,8,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T086.g698,[10,7,8,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T092.g749,[7,10,9,8,2,0,1,6,3,4,5,11,12]⟩,⟨EFLM36Tree.T092.g750,[7,10,9,8,2,0,5,6,3,4,1,11,12]⟩,⟨EFLM36Tree.T094.g763,[10,0,8,9,4,6,5,7,3,1,2,11,12]⟩,⟨EFLM36Tree.T093.g755,[10,0,8,9,4,2,5,7,3,1,6,11,12]⟩,⟨EFLM36Tree.T088.g716,[10,7,8,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T085.g693,[7,10,9,8,2,3,5,6,4,0,1,11,12]⟩,⟨EFLM36Tree.T085.g691,[7,10,9,8,2,3,1,6,4,0,5,11,12]⟩,⟨EFLM36Tree.T085.g692,[7,10,9,8,2,3,4,6,1,0,5,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false]] 10 [34,20,20,18,18,17,17,17,0,0] [3,1,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N134
