module
public import EFL13.M36Bulk.H09B005
public import EFL13.M36Bulk.H09B006
public import EFL13.M36Bulk.H09B007
public import EFL13.M36Census.Batch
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
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T106
@[expose] public section

namespace EFLM36Bulk.D002N135
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T092.g750,[10,7,8,9,6,5,2,0,3,4,1,11,12]⟩,⟨EFLM36Tree.T092.g750,[10,7,8,9,5,6,2,0,3,4,1,11,12]⟩,⟨EFLM36Tree.T092.g749,[10,7,8,9,1,6,2,0,3,4,5,11,12]⟩,⟨EFLM36Tree.T087.g712,[10,7,8,9,6,5,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T087.g712,[10,7,8,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T087.g707,[10,7,8,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T076.g622,[10,6,8,9,2,3,0,1,4,5,7,11,12]⟩,⟨EFLM36Tree.T092.g748,[10,0,8,9,4,6,5,7,3,2,1,11,12]⟩,⟨EFLM36Tree.T094.g762,[10,7,8,9,4,6,2,0,3,1,5,11,12]⟩,⟨EFLM36Tree.T094.g761,[10,7,8,9,4,5,2,0,3,1,6,11,12]⟩,⟨EFLM36Tree.T079.g646,[6,10,9,8,1,0,5,2,3,4,7,11,12]⟩,⟨EFLM36Tree.T087.g706,[10,7,8,9,4,6,2,3,0,5,1,11,12]⟩,⟨EFLM36Tree.T089.g723,[10,7,8,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g627,[10,6,8,9,5,3,0,1,4,2,7,11,12]⟩,⟨EFLM36Tree.T088.g713,[7,10,9,8,2,3,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T088.g714,[7,10,9,8,2,3,4,6,1,5,0,11,12]⟩,⟨EFLM36Tree.T077.g630,[6,10,9,8,0,1,5,3,4,2,7,11,12]⟩,⟨EFLM36Tree.T077.g632,[10,7,8,9,4,5,2,3,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false]] 10 [34,20,20,19,18,17,17,16,0,0] [3,1,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N135

namespace EFLM36Bulk.D002N136
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g693,[10,7,8,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T085.g691,[10,7,8,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T088.g714,[10,7,8,9,4,6,2,3,0,1,5,11,12]⟩,⟨EFLM36Tree.T088.g713,[10,7,8,9,4,5,2,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T077.g630,[10,6,8,9,5,3,0,1,4,2,7,11,12]⟩,⟨EFLM36Tree.T078.g633,[10,6,8,9,4,5,0,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [34,20,20,19,19,17,16,16,0,0] [3,1,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N136

namespace EFLM36Bulk.D002N137
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T092.g751,[0,10,9,8,5,7,1,6,3,4,2,11,12]⟩,⟨EFLM36Tree.T093.g758,[0,10,9,8,5,7,2,6,3,4,1,11,12]⟩,⟨EFLM36Tree.T092.g752,[10,0,8,9,4,6,5,7,3,2,1,11,12]⟩,⟨EFLM36Tree.T093.g759,[10,0,8,9,4,6,5,7,3,1,2,11,12]⟩,⟨EFLM36Tree.T093.g756,[10,0,8,9,4,2,5,7,3,1,6,11,12]⟩,⟨EFLM36Tree.T079.g644,[6,10,9,8,1,0,5,2,3,4,7,11,12]⟩,⟨EFLM36Tree.T086.g702,[10,7,8,9,4,6,2,3,0,5,1,11,12]⟩,⟨EFLM36Tree.T088.g720,[10,7,8,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T076.g620,[10,7,8,9,5,1,2,3,4,0,6,11,12]⟩,⟨EFLM36Tree.T087.g712,[7,10,9,8,3,2,5,6,4,1,0,11,12]⟩,⟨EFLM36Tree.T087.g712,[7,10,9,8,3,2,6,5,4,1,0,11,12]⟩,⟨EFLM36Tree.T087.g707,[7,10,9,8,3,2,1,6,4,5,0,11,12]⟩,⟨EFLM36Tree.T076.g622,[6,10,9,8,1,0,2,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T087.g710,[7,10,9,8,3,2,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T087.g711,[7,10,9,8,3,2,4,6,1,5,0,11,12]⟩,⟨EFLM36Tree.T076.g624,[6,10,9,8,1,0,5,3,4,2,7,11,12]⟩,⟨EFLM36Tree.T077.g631,[10,7,8,9,4,5,2,3,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false]] 10 [34,21,20,18,18,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N137

namespace EFLM36Bulk.D002N138
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T094.g763,[0,10,9,8,5,7,4,6,3,2,1,11,12]⟩,⟨EFLM36Tree.T093.g755,[0,10,9,8,5,7,4,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T087.g711,[10,7,8,9,4,6,2,3,0,1,5,11,12]⟩,⟨EFLM36Tree.T087.g710,[10,7,8,9,4,5,2,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T076.g624,[10,6,8,9,5,3,0,1,4,2,7,11,12]⟩,⟨EFLM36Tree.T089.g723,[7,10,9,8,3,2,4,6,5,1,0,11,12]⟩,⟨EFLM36Tree.T087.g706,[7,10,9,8,3,2,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g627,[6,10,9,8,1,0,5,3,4,2,7,11,12]⟩,⟨EFLM36Tree.T077.g628,[10,6,8,9,4,5,0,1,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false]] 10 [34,21,20,19,18,17,16,16,0,0] [3,0,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N138

namespace EFLM36Bulk.D002N139
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g692,[10,7,8,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g632,[7,10,9,8,3,2,4,5,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [34,21,20,19,19,16,16,16,0,0] [3,0,1,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N139

namespace EFLM36Bulk.D002N140
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T089.g721,[7,10,9,8,2,3,5,6,4,0,1,11,12]⟩,⟨EFLM36Tree.T086.g698,[7,10,9,8,2,3,1,6,4,0,5,11,12]⟩,⟨EFLM36Tree.T088.g720,[7,10,9,8,2,3,4,6,5,1,0,11,12]⟩,⟨EFLM36Tree.T086.g702,[7,10,9,8,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T076.g620,[7,10,9,8,2,3,5,1,4,0,6,11,12]⟩,⟨EFLM36Tree.T077.g625,[10,7,8,9,4,5,2,3,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false]] 10 [34,21,21,18,18,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N140

namespace EFLM36Bulk.D002N141
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g716,[7,10,9,8,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g631,[7,10,9,8,2,3,5,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [34,21,21,19,18,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N141

namespace EFLM36Bulk.D002N142
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,20,20,18,18,17,17,16,0,0] [2,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,true,false,false],[false,false,false,false,true,true,false,false,false],[false,false,true,false,false,false,true,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N143.done,EFLM36Bulk.D002N144.done,EFLM36Bulk.D002N145.done,EFLM36Bulk.D002N146.done,EFLM36Bulk.D002N147.done,EFLM36Bulk.D002N148.done,EFLM36Bulk.D002N149.done,EFLM36Bulk.D002N150.done,EFLM36Bulk.D002N151.done,True.intro⟩
end EFLM36Bulk.D002N142

namespace EFLM36Bulk.D002N152
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [35,20,20,19,18,17,16,16,0,0] [2,1,1,0,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false],[false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false],[false,false,false,true,true,false,false,false,false],[true,false,false,false,false,true,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N153.done,EFLM36Bulk.D002N154.done,EFLM36Bulk.D002N155.done,EFLM36Bulk.D002N156.done,EFLM36Bulk.D002N157.done,EFLM36Bulk.D002N158.done,EFLM36Bulk.D002N159.done,EFLM36Bulk.D002N160.done,True.intro⟩
end EFLM36Bulk.D002N152

namespace EFLM36Bulk.D002N161
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g828,[9,1,2,10,3,4,6,7,0,5,8,11,12]⟩,⟨EFLM36Tree.T102.g829,[9,1,2,10,3,0,6,7,5,4,8,11,12]⟩,⟨EFLM36Tree.T102.g829,[9,1,2,10,0,3,6,7,5,4,8,11,12]⟩,⟨EFLM36Tree.T102.g828,[10,1,2,9,0,5,6,7,3,4,8,11,12]⟩,⟨EFLM36Tree.T102.g830,[9,1,2,10,4,3,6,7,5,8,0,11,12]⟩,⟨EFLM36Tree.T103.g839,[9,1,2,10,3,4,7,8,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [35,20,20,19,19,16,16,16,0,0] [2,1,1,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N161

namespace EFLM36Bulk.D002N162
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,21,20,18,18,17,16,16,0,0] [2,0,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false],[false,false,false,false,true,true,false,false,false],[false,false,true,false,false,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N163.done,EFLM36Bulk.D002N164.done,EFLM36Bulk.D002N165.done,EFLM36Bulk.D002N166.done,EFLM36Bulk.D002N167.done,EFLM36Bulk.D002N168.done,EFLM36Bulk.D002N169.done,EFLM36Bulk.D002N170.done,True.intro⟩
end EFLM36Bulk.D002N162

namespace EFLM36Bulk.D002N171
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g796,[9,6,7,10,3,4,1,2,0,5,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[9,1,0,10,5,3,6,7,2,4,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[9,6,7,10,3,0,1,2,5,4,8,11,12]⟩,⟨EFLM36Tree.T106.g861,[9,1,0,10,5,2,6,7,3,4,8,11,12]⟩,⟨EFLM36Tree.T099.g807,[9,7,6,10,2,4,1,3,5,8,0,11,12]⟩,⟨EFLM36Tree.T106.g863,[9,1,0,10,5,4,6,7,3,2,8,11,12]⟩,⟨EFLM36Tree.T103.g836,[7,10,9,8,2,1,4,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [35,21,20,19,18,16,16,16,0,0] [2,0,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N171
