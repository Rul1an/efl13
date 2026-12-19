module
public import EFL13.M36Bulk.H09B021
public import EFL13.M36Bulk.H09B022
public import EFL13.M36Bulk.H09B023
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N270
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[0,7,9,8,6,5,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[0,7,9,8,6,5,4,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[0,7,9,8,6,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[9,7,1,0,8,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[0,7,9,8,6,4,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[0,7,9,8,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[1,7,9,8,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[9,7,1,0,8,4,3,5,6,2,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[1,7,9,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[9,7,1,6,8,3,2,5,0,4,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[9,7,2,0,8,3,4,6,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [36,33,22,18,17,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N270

namespace EFLM36Bulk.D003N271
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g268,[0,7,9,8,6,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T047.g387,[9,7,1,0,8,3,5,4,6,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [36,33,22,19,16,16,16,0,0,0] [3,3,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N271

namespace EFLM36Bulk.D003N272
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[9,7,0,6,8,4,3,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[0,8,6,9,7,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[7,6,9,0,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[0,8,6,9,7,4,3,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[6,8,0,9,7,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[0,8,6,9,7,4,3,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,32,22,18,17,16,16,0,0,0] [2,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N272

namespace EFLM36Bulk.D003N273
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g384,[6,8,0,9,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,32,22,19,16,16,16,0,0,0] [2,4,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N273

namespace EFLM36Bulk.D003N274
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g414,[0,7,9,6,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[0,6,9,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[0,6,9,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[5,7,9,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[5,7,9,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[7,5,9,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[7,6,9,1,8,2,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[7,0,9,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,33,22,18,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N274

namespace EFLM36Bulk.D003N276
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,34,20,18,17,17,16,0,0,0] [3,3,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false],[false,false,true,true,false,true,false,false,false],[false,false,true,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false],[false,true,false,true,true,false,false,false,false],[false,true,true,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false],[true,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N277.done,EFLM36Bulk.D003N278.done,EFLM36Bulk.D003N279.done,EFLM36Bulk.D003N280.done,EFLM36Bulk.D003N281.done,EFLM36Bulk.D003N282.done,EFLM36Bulk.D003N283.done,EFLM36Bulk.D003N284.done,EFLM36Bulk.D003N285.done,EFLM36Bulk.D003N286.done,EFLM36Bulk.D003N287.done,EFLM36Bulk.D003N288.done,EFLM36Bulk.D003N289.done,EFLM36Bulk.D003N290.done,True.intro⟩
end EFLM36Bulk.D003N276

namespace EFLM36Bulk.D003N291
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[9,0,7,6,8,4,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[9,0,7,6,8,3,5,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[9,0,7,6,8,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[9,1,7,0,8,2,5,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[9,1,7,0,8,3,5,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[2,9,7,8,0,6,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[9,0,7,6,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[1,9,7,8,0,5,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[1,9,7,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[1,9,7,8,6,5,3,2,4,0,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[9,0,7,6,8,3,4,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,34,20,19,17,16,16,0,0,0] [3,3,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N291

namespace EFLM36Bulk.D003N292
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g267,[0,9,7,8,6,5,3,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T032.g269,[0,9,7,8,6,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[0,9,7,8,6,4,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[0,9,7,8,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[9,1,7,0,8,3,5,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[0,9,7,8,6,4,3,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[1,9,7,8,0,5,2,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[9,1,7,6,8,3,5,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[1,9,7,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[9,1,7,0,8,4,5,3,6,2,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[9,2,7,0,8,3,6,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [36,34,21,18,17,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N292

namespace EFLM36Bulk.D003N293
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g268,[0,9,7,8,6,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T047.g387,[9,1,7,0,8,3,5,4,6,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,34,21,19,16,16,16,0,0,0] [3,3,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N293

namespace EFLM36Bulk.D003N294
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [36,35,20,18,17,16,16,0,0,0] [3,2,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false],[false,false,true,false,true,true,false,false,false],[false,false,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false],[false,true,false,true,true,false,false,false,false],[false,true,true,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false],[true,false,false,true,true,false,false,false,false],[true,false,true,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N295.done,EFLM36Bulk.D003N296.done,EFLM36Bulk.D003N297.done,EFLM36Bulk.D003N298.done,EFLM36Bulk.D003N299.done,EFLM36Bulk.D003N300.done,EFLM36Bulk.D003N301.done,EFLM36Bulk.D003N302.done,EFLM36Bulk.D003N303.done,EFLM36Bulk.D003N304.done,EFLM36Bulk.D003N305.done,EFLM36Bulk.D003N306.done,EFLM36Bulk.D003N307.done,EFLM36Bulk.D003N308.done,True.intro⟩
end EFLM36Bulk.D003N294

namespace EFLM36Bulk.D003N309
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T045.g373,[9,0,4,7,8,5,6,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[9,0,4,7,8,3,6,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[9,0,4,7,8,3,6,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T057.g467,[8,0,3,1,9,2,6,4,7,5,10,11,12]⟩,⟨EFLM36Tree.T054.g440,[8,0,4,1,9,2,5,6,7,3,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[9,0,4,6,8,3,5,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T038.g312,[0,7,9,8,1,5,4,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[8,0,4,6,9,2,5,1,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [36,35,20,19,16,16,16,0,0,0] [3,2,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N309

namespace EFLM36Bulk.D003N310
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g347,[0,9,7,8,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[9,6,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[9,6,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[0,9,7,8,2,4,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[0,9,7,8,2,4,5,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[0,9,7,8,1,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[0,9,7,8,1,4,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[8,5,0,6,9,4,1,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [36,35,21,18,16,16,16,0,0,0] [3,2,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N310
