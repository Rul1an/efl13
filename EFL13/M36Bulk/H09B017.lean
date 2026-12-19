module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N137
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g356,[7,9,0,6,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[7,1,9,8,0,3,4,5,2,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] 9 [67,41,41,36,34,32,0,0,0] [2,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N137

namespace EFLM36Bulk.D003N144
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g413,[7,0,9,6,8,1,5,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[7,0,9,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[6,1,9,7,8,2,0,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[6,0,9,7,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[6,0,9,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [66,40,40,36,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N144

namespace EFLM36Bulk.D003N145
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g409,[7,0,9,6,8,3,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[6,0,9,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [66,40,40,37,33,32,0,0,0] [3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N145

namespace EFLM36Bulk.D003N146
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g415,[7,0,9,6,8,2,1,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[6,0,9,7,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[6,0,9,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [66,41,40,36,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N146

namespace EFLM36Bulk.D003N147
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[7,0,9,6,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [66,41,40,37,32,32,0,0,0] [3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N147

namespace EFLM36Bulk.D003N148
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[6,0,9,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [66,41,41,36,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N148

namespace EFLM36Bulk.D003N149
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T052.g428,[8,1,9,5,7,4,3,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[8,1,9,5,7,3,4,6,2,0,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[8,1,9,5,7,0,4,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[8,2,9,7,1,3,4,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g435,[8,2,9,7,1,4,3,5,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[8,2,9,7,1,0,4,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[8,1,9,7,0,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T056.g455,[0,7,9,2,8,4,5,3,6,1,10,11,12]⟩,⟨EFLM36Tree.T052.g425,[5,7,9,3,8,2,1,0,6,4,10,11,12]⟩,⟨EFLM36Tree.T056.g459,[8,2,9,7,0,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[8,1,9,7,6,3,4,5,2,0,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[8,1,9,7,0,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T055.g447,[8,1,9,7,6,2,3,5,4,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [67,40,40,36,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N149

namespace EFLM36Bulk.D003N150
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[1,7,9,0,8,5,6,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[0,7,9,1,8,3,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[5,7,9,0,8,2,1,4,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [67,40,40,37,32,32,0,0,0] [2,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N150

namespace EFLM36Bulk.D003N151
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g435,[1,7,9,2,8,5,6,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g422,[1,7,9,2,8,5,6,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T056.g458,[7,0,9,5,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g460,[0,7,9,1,8,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [67,41,40,36,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N151

namespace EFLM36Bulk.D003N165
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g413,[7,9,0,6,8,1,5,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[7,9,0,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[6,9,1,7,8,2,0,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[6,9,0,7,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[6,9,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [68,40,40,34,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N165

namespace EFLM36Bulk.D003N166
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g409,[7,9,0,6,8,3,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[6,9,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [68,40,40,35,33,32,0,0,0] [3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N166

namespace EFLM36Bulk.D003N167
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g415,[7,9,0,6,8,2,1,4,3,5,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[6,9,0,7,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[6,9,0,7,8,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [68,41,40,34,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N167
