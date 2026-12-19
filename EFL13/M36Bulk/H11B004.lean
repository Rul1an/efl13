module
public import EFL13.M36Bulk.H10B013
public import EFL13.M36Bulk.H10B014
public import EFL13.M36Bulk.H10B015
public import EFL13.M36Bulk.H10B016
public import EFL13.M36Bulk.H10B017
public import EFL13.M36Bulk.H10B018
public import EFL13.M36Bulk.H10B019
public import EFL13.M36Bulk.H10B020
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T076
public import EFL13.M36Tree.T077
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
public import EFL13.M36Tree.T088
public import EFL13.M36Tree.T089
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T106
@[expose] public section

namespace EFLM36Bulk.D002N067
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g584,[8,10,7,9,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T071.g577,[7,10,8,9,2,3,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g568,[8,10,7,9,4,5,1,2,3,0,6,11,12]⟩,⟨EFLM36Tree.T088.g720,[9,7,10,8,2,3,5,4,6,0,1,11,12]⟩,⟨EFLM36Tree.T086.g702,[9,7,10,8,2,3,1,4,6,0,5,11,12]⟩,⟨EFLM36Tree.T077.g625,[8,10,7,9,4,5,0,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T089.g721,[9,7,10,8,2,3,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T086.g698,[9,7,10,8,2,3,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T076.g620,[9,7,10,8,2,3,4,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T088.g716,[9,7,10,8,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g631,[9,7,10,8,2,3,5,4,0,1,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [17,16,11,11,10,8,8,8,8,0,0] [3,4,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N067

namespace EFLM36Bulk.D002N068
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [17,17,10,10,10,9,8,8,8,0,0] [3,3,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,true,true,true,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N069.done,EFLM36Bulk.D002N070.done,EFLM36Bulk.D002N071.done,EFLM36Bulk.D002N072.done,EFLM36Bulk.D002N073.done,EFLM36Bulk.D002N074.done,EFLM36Bulk.D002N075.done,EFLM36Bulk.D002N076.done,EFLM36Bulk.D002N085.done,EFLM36Bulk.D002N086.done,EFLM36Bulk.D002N095.done,EFLM36Bulk.D002N096.done,True.intro⟩
end EFLM36Bulk.D002N068

namespace EFLM36Bulk.D002N097
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [17,17,11,10,10,8,8,8,8,0,0] [3,3,0,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N098.done,EFLM36Bulk.D002N099.done,EFLM36Bulk.D002N100.done,EFLM36Bulk.D002N101.done,EFLM36Bulk.D002N102.done,EFLM36Bulk.D002N103.done,True.intro⟩
end EFLM36Bulk.D002N097

namespace EFLM36Bulk.D002N105
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,16,10,10,9,9,9,8,8,0,0] [3,4,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,true,true,false,false],[false,false,false,true,true,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,true,false,false,false,false,true,true,false,false],[false,true,false,true,false,false,true,false,false,false],[false,true,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false],[true,false,false,true,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N106.done,EFLM36Bulk.D002N107.done,EFLM36Bulk.D002N108.done,EFLM36Bulk.D002N109.done,EFLM36Bulk.D002N110.done,EFLM36Bulk.D002N111.done,EFLM36Bulk.D002N112.done,EFLM36Bulk.D002N113.done,EFLM36Bulk.D002N114.done,EFLM36Bulk.D002N115.done,EFLM36Bulk.D002N116.done,EFLM36Bulk.D002N117.done,EFLM36Bulk.D002N118.done,EFLM36Bulk.D002N119.done,True.intro⟩
end EFLM36Bulk.D002N105

namespace EFLM36Bulk.D002N120
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [18,16,11,10,9,9,8,8,8,0,0] [3,4,0,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N121.done,EFLM36Bulk.D002N122.done,EFLM36Bulk.D002N123.done,EFLM36Bulk.D002N124.done,EFLM36Bulk.D002N125.done,EFLM36Bulk.D002N126.done,EFLM36Bulk.D002N127.done,EFLM36Bulk.D002N128.done,EFLM36Bulk.D002N129.done,EFLM36Bulk.D002N130.done,EFLM36Bulk.D002N131.done,True.intro⟩
end EFLM36Bulk.D002N120

namespace EFLM36Bulk.D002N132
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T071.g584,[10,8,7,9,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T071.g577,[10,7,8,9,2,3,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g568,[10,8,7,9,4,5,1,2,3,0,6,11,12]⟩,⟨EFLM36Tree.T088.g720,[7,9,10,8,2,3,5,4,6,0,1,11,12]⟩,⟨EFLM36Tree.T086.g702,[7,9,10,8,2,3,1,4,6,0,5,11,12]⟩,⟨EFLM36Tree.T077.g625,[10,8,7,9,4,5,0,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T089.g721,[7,9,10,8,2,3,4,5,6,0,1,11,12]⟩,⟨EFLM36Tree.T086.g698,[7,9,10,8,2,3,4,1,6,0,5,11,12]⟩,⟨EFLM36Tree.T076.g620,[7,9,10,8,2,3,4,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T088.g716,[7,9,10,8,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T077.g631,[7,9,10,8,2,3,5,4,0,1,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,16,11,11,9,8,8,8,8,0,0] [3,4,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N132

namespace EFLM36Bulk.D002N133
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [18,17,10,10,9,9,8,8,8,0,0] [3,3,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,false,true,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N134.done,EFLM36Bulk.D002N135.done,EFLM36Bulk.D002N136.done,EFLM36Bulk.D002N137.done,EFLM36Bulk.D002N138.done,EFLM36Bulk.D002N139.done,EFLM36Bulk.D002N140.done,EFLM36Bulk.D002N141.done,EFLM36Bulk.D002N142.done,EFLM36Bulk.D002N152.done,EFLM36Bulk.D002N161.done,EFLM36Bulk.D002N162.done,EFLM36Bulk.D002N171.done,EFLM36Bulk.D002N172.done,True.intro⟩
end EFLM36Bulk.D002N133

namespace EFLM36Bulk.D002N173
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [18,17,11,10,9,8,8,8,8,0,0] [3,3,0,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N174.done,EFLM36Bulk.D002N175.done,EFLM36Bulk.D002N176.done,EFLM36Bulk.D002N177.done,EFLM36Bulk.D002N178.done,EFLM36Bulk.D002N187.done,EFLM36Bulk.D002N188.done,EFLM36Bulk.D002N189.done,True.intro⟩
end EFLM36Bulk.D002N173

namespace EFLM36Bulk.D002N190
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T088.g717,[10,7,8,9,2,3,4,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T086.g699,[10,7,8,9,2,3,4,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T076.g621,[10,7,8,9,2,3,4,5,0,1,6,11,12]⟩,⟨EFLM36Tree.T102.g827,[9,8,1,10,3,4,6,7,0,5,2,11,12]⟩,⟨EFLM36Tree.T105.g856,[9,8,1,10,3,4,6,7,2,5,0,11,12]⟩,⟨EFLM36Tree.T105.g856,[9,8,1,10,3,4,7,6,2,5,0,11,12]⟩,⟨EFLM36Tree.T102.g827,[8,9,10,1,3,4,0,5,6,7,2,11,12]⟩,⟨EFLM36Tree.T106.g858,[8,9,10,0,3,4,5,2,6,7,1,11,12]⟩,⟨EFLM36Tree.T103.g834,[7,9,10,8,1,2,3,4,0,5,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,11,11,8,8,8,8,8,0,0] [3,3,0,0,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N190

namespace EFLM36Bulk.D002N191
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,16,10,10,9,9,8,8,8,0,0] [2,4,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N192.done,EFLM36Bulk.D002N193.done,EFLM36Bulk.D002N194.done,EFLM36Bulk.D002N195.done,EFLM36Bulk.D002N196.done,EFLM36Bulk.D002N197.done,EFLM36Bulk.D002N198.done,EFLM36Bulk.D002N212.done,EFLM36Bulk.D002N213.done,True.intro⟩
end EFLM36Bulk.D002N191

namespace EFLM36Bulk.D002N214
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,16,11,10,9,8,8,8,8,0,0] [2,4,0,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N215.done,EFLM36Bulk.D002N216.done,EFLM36Bulk.D002N217.done,EFLM36Bulk.D002N218.done,EFLM36Bulk.D002N219.done,EFLM36Bulk.D002N220.done,EFLM36Bulk.D002N221.done,True.intro⟩
end EFLM36Bulk.D002N214

namespace EFLM36Bulk.D002N222
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T085.g690,[7,8,10,9,2,3,4,6,1,0,5,11,12]⟩,⟨EFLM36Tree.T075.g615,[8,10,6,9,4,5,0,1,2,3,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[6,8,10,9,1,2,4,3,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g775,[6,8,10,9,1,2,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T095.g776,[6,8,10,9,1,2,5,0,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g842,[7,8,10,9,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,16,11,11,8,8,8,8,8,0,0] [2,4,0,0,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N222
