module
public import EFL13.M36Bulk.H09B017
public import EFL13.M36Bulk.H09B018
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
@[expose] public section

namespace EFLM36Bulk.D003N162
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g328,[5,9,6,8,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[5,9,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T054.g446,[8,9,0,6,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[7,9,5,8,6,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[5,9,7,8,6,2,1,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[5,9,7,8,6,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[7,9,5,6,8,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[7,9,6,8,5,2,1,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[5,9,7,6,8,2,1,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[7,9,6,5,8,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[5,9,7,6,8,2,1,3,0,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [34,34,21,20,17,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N162

namespace EFLM36Bulk.D003N163
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g332,[5,9,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T054.g446,[6,9,7,8,0,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [34,34,21,21,16,16,16,0,0,0] [3,3,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N163

namespace EFLM36Bulk.D003N164
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [35,34,20,20,17,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N165.done,EFLM36Bulk.D003N166.done,EFLM36Bulk.D003N167.done,EFLM36Bulk.D003N168.done,EFLM36Bulk.D003N169.done,EFLM36Bulk.D003N170.done,EFLM36Bulk.D003N171.done,EFLM36Bulk.D003N172.done,True.intro⟩
end EFLM36Bulk.D003N164

namespace EFLM36Bulk.D003N173
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g414,[7,9,0,6,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[6,9,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[6,9,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[7,9,5,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[7,9,5,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[5,9,7,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[6,9,7,1,8,2,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[0,9,7,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [35,34,21,20,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N173

namespace EFLM36Bulk.D003N174
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g411,[8,2,9,6,7,5,4,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[8,2,9,6,7,4,5,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[8,2,9,6,7,1,5,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[8,2,9,6,7,0,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[6,2,9,8,7,3,0,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[6,2,9,8,7,3,0,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[7,2,9,8,6,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[6,2,9,8,7,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[6,2,9,7,8,3,0,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[6,2,9,7,8,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[7,2,9,6,8,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[6,2,9,7,8,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[6,2,9,7,8,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[8,4,9,7,0,2,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[8,2,9,5,7,3,4,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[8,2,9,7,5,3,4,0,1,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[8,2,9,5,7,4,3,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[8,2,9,7,5,4,3,0,1,6,10,11,12]⟩,⟨EFLM36Tree.T051.g419,[8,2,9,5,7,0,4,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[8,2,9,6,7,4,1,3,0,5,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[8,2,9,7,6,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[8,2,9,6,7,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[8,1,9,6,7,2,3,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [35,35,20,20,16,16,16,0,0,0] [2,2,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N174

namespace EFLM36Bulk.D003N177
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,false,true,false,false,false]] 10 [36,32,20,19,19,18,17,0,0,0] [3,4,1,0,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N177

namespace EFLM36Bulk.D003N178
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [36,32,20,19,19,19,16,0,0,0] [3,4,1,0,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N178

namespace EFLM36Bulk.D003N179
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false]] 10 [36,32,21,19,18,18,17,0,0,0] [3,4,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N179

namespace EFLM36Bulk.D003N180
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [36,32,21,19,19,18,16,0,0,0] [3,4,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N180

namespace EFLM36Bulk.D003N181
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g326,[9,7,5,6,8,4,1,2,3,0,10,11,12]⟩,⟨EFLM36Tree.T038.g313,[9,7,6,5,8,4,2,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[9,7,5,6,8,2,1,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T037.g304,[9,7,5,6,8,3,0,2,4,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,true,false,false,true,false,false,false]] 10 [36,33,20,19,18,18,17,0,0,0] [3,3,1,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N181

namespace EFLM36Bulk.D003N182
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[9,7,5,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[9,7,5,6,8,3,0,1,4,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [36,33,20,19,19,18,16,0,0,0] [3,3,1,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N182

namespace EFLM36Bulk.D003N183
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g321,[9,7,6,5,8,2,1,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[9,7,6,5,8,3,0,1,4,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false]] 10 [36,33,21,18,18,18,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N183
