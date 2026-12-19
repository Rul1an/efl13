module
public import EFL13.M36Bulk.H09B007
public import EFL13.M36Bulk.H09B008
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T077
public import EFL13.M36Tree.T079
public import EFL13.M36Tree.T084
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
public import EFL13.M36Tree.T087
public import EFL13.M36Tree.T088
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T093
public import EFL13.M36Tree.T094
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T106
@[expose] public section

namespace EFLM36Bulk.D002N172
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g827,[9,1,8,10,3,4,6,7,0,5,2,11,12]⟩,⟨EFLM36Tree.T105.g856,[9,1,8,10,3,4,6,7,2,5,0,11,12]⟩,⟨EFLM36Tree.T105.g856,[9,1,8,10,3,4,7,6,2,5,0,11,12]⟩,⟨EFLM36Tree.T102.g827,[8,10,9,1,3,4,0,5,6,7,2,11,12]⟩,⟨EFLM36Tree.T106.g858,[8,10,9,0,3,4,5,2,6,7,1,11,12]⟩,⟨EFLM36Tree.T103.g834,[7,10,9,8,1,2,3,4,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,21,21,18,18,16,16,16,0,0] [2,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N172

namespace EFLM36Bulk.D002N174
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T093.g753,[0,10,9,8,5,7,6,3,4,1,2,11,12]⟩,⟨EFLM36Tree.T093.g760,[10,0,8,9,5,6,7,3,4,1,2,11,12]⟩,⟨EFLM36Tree.T093.g757,[10,0,8,9,5,2,7,3,4,1,6,11,12]⟩,⟨EFLM36Tree.T079.g643,[6,10,9,8,1,0,2,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T086.g701,[10,7,8,9,3,6,2,4,0,5,1,11,12]⟩,⟨EFLM36Tree.T088.g719,[10,7,8,9,3,6,2,4,1,0,5,11,12]⟩,⟨EFLM36Tree.T076.g618,[10,7,8,9,3,1,2,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T087.g708,[7,10,9,8,3,2,5,4,1,6,0,11,12]⟩,⟨EFLM36Tree.T087.g709,[7,10,9,8,3,2,6,4,1,5,0,11,12]⟩,⟨EFLM36Tree.T076.g619,[6,10,9,8,1,0,3,4,5,2,7,11,12]⟩,⟨EFLM36Tree.T088.g715,[10,7,8,9,3,4,2,1,0,5,6,11,12]⟩,⟨EFLM36Tree.T088.g715,[10,7,8,9,3,4,2,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T077.g629,[10,7,8,9,3,5,2,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,22,20,18,17,17,17,16,0,0] [3,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N174

namespace EFLM36Bulk.D002N175
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T087.g709,[10,7,8,9,3,6,2,4,0,1,5,11,12]⟩,⟨EFLM36Tree.T087.g708,[10,7,8,9,3,5,2,4,0,1,6,11,12]⟩,⟨EFLM36Tree.T076.g619,[10,6,8,9,1,3,0,4,5,2,7,11,12]⟩,⟨EFLM36Tree.T089.g722,[10,7,8,9,3,4,2,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T087.g705,[10,7,8,9,3,4,2,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T077.g626,[10,6,8,9,1,5,0,4,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [34,22,20,19,17,17,16,16,0,0] [3,0,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N175

namespace EFLM36Bulk.D002N176
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g719,[7,10,9,8,3,2,6,4,5,1,0,11,12]⟩,⟨EFLM36Tree.T086.g701,[7,10,9,8,3,2,6,4,1,0,5,11,12]⟩,⟨EFLM36Tree.T076.g618,[7,10,9,8,3,2,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T088.g718,[10,7,8,9,3,4,2,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T086.g700,[10,7,8,9,3,4,2,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T076.g623,[10,7,8,9,3,5,2,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [34,22,21,18,17,17,16,16,0,0] [3,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N176

namespace EFLM36Bulk.D002N177
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g715,[7,10,9,8,3,2,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g629,[7,10,9,8,3,2,5,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,22,21,19,17,16,16,16,0,0] [3,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N177

namespace EFLM36Bulk.D002N178
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,22,20,18,17,17,16,16,0,0] [2,0,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false],[false,false,false,true,false,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,false,true,false,false,true,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N179.done,EFLM36Bulk.D002N180.done,EFLM36Bulk.D002N181.done,EFLM36Bulk.D002N182.done,EFLM36Bulk.D002N183.done,EFLM36Bulk.D002N184.done,EFLM36Bulk.D002N185.done,EFLM36Bulk.D002N186.done,True.intro⟩
end EFLM36Bulk.D002N178

namespace EFLM36Bulk.D002N187
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g796,[9,7,6,10,3,4,1,2,0,5,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[9,0,1,10,5,3,6,7,2,4,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[9,7,6,10,3,0,1,2,5,4,8,11,12]⟩,⟨EFLM36Tree.T106.g861,[9,0,1,10,5,2,6,7,3,4,8,11,12]⟩,⟨EFLM36Tree.T099.g807,[9,6,7,10,2,4,1,3,5,8,0,11,12]⟩,⟨EFLM36Tree.T106.g863,[9,0,1,10,5,4,6,7,3,2,8,11,12]⟩,⟨EFLM36Tree.T103.g836,[7,9,10,8,2,1,4,3,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [35,22,20,19,17,16,16,16,0,0] [2,0,1,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N187

namespace EFLM36Bulk.D002N188
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g795,[9,7,8,10,3,4,1,2,0,5,6,11,12]⟩,⟨EFLM36Tree.T100.g810,[9,6,0,10,2,5,1,8,4,3,7,11,12]⟩,⟨EFLM36Tree.T100.g810,[9,0,6,10,5,2,8,1,4,3,7,11,12]⟩,⟨EFLM36Tree.T106.g859,[9,0,7,10,5,2,6,1,3,4,8,11,12]⟩,⟨EFLM36Tree.T106.g857,[9,0,8,10,5,3,6,4,2,1,7,11,12]⟩,⟨EFLM36Tree.T106.g857,[9,8,0,10,3,5,4,6,2,1,7,11,12]⟩,⟨EFLM36Tree.T103.g833,[7,9,10,8,1,2,3,4,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false]] 10 [35,22,21,18,17,16,16,16,0,0] [2,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N188

namespace EFLM36Bulk.D002N189
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g808,[9,6,7,10,2,3,1,5,4,0,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,22,21,19,16,16,16,16,0,0] [2,0,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N189

namespace EFLM36Bulk.D002N192
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T086.g697,[10,8,7,9,6,5,4,0,2,3,1,11,12]⟩,⟨EFLM36Tree.T086.g697,[10,8,7,9,5,6,4,0,2,3,1,11,12]⟩,⟨EFLM36Tree.T085.g694,[10,8,7,9,1,6,4,0,2,3,5,11,12]⟩,⟨EFLM36Tree.T086.g697,[10,7,8,9,6,5,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T086.g697,[10,7,8,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T085.g694,[10,7,8,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T075.g613,[10,6,8,9,2,3,0,1,4,5,7,11,12]⟩,⟨EFLM36Tree.T085.g694,[8,10,7,9,4,0,1,6,2,3,5,11,12]⟩,⟨EFLM36Tree.T086.g697,[8,10,7,9,4,0,5,6,2,3,1,11,12]⟩,⟨EFLM36Tree.T094.g764,[0,8,10,9,5,7,3,1,4,6,2,11,12]⟩,⟨EFLM36Tree.T094.g764,[8,0,10,9,3,1,5,7,4,6,2,11,12]⟩,⟨EFLM36Tree.T094.g764,[8,10,0,9,3,1,4,6,5,7,2,11,12]⟩,⟨EFLM36Tree.T075.g616,[8,10,6,9,4,2,5,3,0,1,7,11,12]⟩,⟨EFLM36Tree.T085.g694,[8,7,10,9,4,0,2,3,1,6,5,11,12]⟩,⟨EFLM36Tree.T086.g697,[8,7,10,9,4,0,2,3,5,6,1,11,12]⟩,⟨EFLM36Tree.T075.g616,[8,6,10,9,4,2,0,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T086.g697,[7,10,8,9,2,3,6,5,4,0,1,11,12]⟩,⟨EFLM36Tree.T086.g697,[7,10,8,9,2,3,5,6,4,0,1,11,12]⟩,⟨EFLM36Tree.T085.g694,[7,10,8,9,2,3,1,6,4,0,5,11,12]⟩,⟨EFLM36Tree.T075.g613,[6,10,8,9,0,1,2,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T085.g694,[7,8,10,9,2,3,4,0,1,6,5,11,12]⟩,⟨EFLM36Tree.T086.g697,[7,8,10,9,2,3,4,0,5,6,1,11,12]⟩,⟨EFLM36Tree.T075.g616,[6,8,10,9,0,1,4,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T075.g613,[6,8,10,9,0,1,4,5,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,false,false,true,true,false,false,false]] 10 [32,20,20,18,18,17,17,16,0,0] [4,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N192

namespace EFLM36Bulk.D002N193
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g689,[10,7,8,9,5,6,2,3,4,0,1,11,12]⟩,⟨EFLM36Tree.T084.g686,[10,7,8,9,1,6,2,3,4,0,5,11,12]⟩,⟨EFLM36Tree.T086.g704,[10,8,7,9,4,6,2,0,3,1,5,11,12]⟩,⟨EFLM36Tree.T086.g703,[10,8,7,9,4,5,2,0,3,1,6,11,12]⟩,⟨EFLM36Tree.T086.g704,[10,7,8,9,4,6,2,3,0,1,5,11,12]⟩,⟨EFLM36Tree.T086.g703,[10,7,8,9,4,5,2,3,0,1,6,11,12]⟩,⟨EFLM36Tree.T076.g617,[10,6,8,9,5,3,0,1,4,2,7,11,12]⟩,⟨EFLM36Tree.T085.g696,[7,8,10,9,2,3,4,0,6,5,1,11,12]⟩,⟨EFLM36Tree.T085.g695,[7,8,10,9,2,3,4,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T075.g614,[6,10,8,9,0,1,5,3,4,2,7,11,12]⟩,⟨EFLM36Tree.T075.g614,[6,8,10,9,0,1,5,4,3,2,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,false,false,false,false]] 10 [32,20,20,19,18,17,16,16,0,0] [4,1,1,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N193

namespace EFLM36Bulk.D002N194
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g690,[10,7,8,9,4,6,2,3,1,0,5,11,12]⟩,⟨EFLM36Tree.T075.g615,[6,8,10,9,0,1,4,5,2,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [32,20,20,19,19,16,16,16,0,0] [4,1,1,0,0,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N194
