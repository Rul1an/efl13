module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T049
@[expose] public section

namespace EFLM36Bulk.D003N072
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g297,[6,8,9,5,7,2,3,4,1,0,10,11,12]⟩,⟨EFLM36Tree.T036.g299,[5,7,8,9,6,0,1,4,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false]] 10 [34,33,22,21,18,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N072

namespace EFLM36Bulk.D003N073
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g298,[7,5,9,8,6,0,4,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false]] 10 [34,33,22,21,19,16,16,0,0,0] [3,3,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N073

namespace EFLM36Bulk.D003N074
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[8,5,6,9,7,1,4,0,3,2,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[8,6,5,9,7,2,4,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T038.g313,[8,6,5,9,7,3,4,2,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,32,22,20,18,17,17,0,0,0] [2,4,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N074

namespace EFLM36Bulk.D003N075
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g322,[8,6,5,9,7,2,3,0,1,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false]] 10 [35,32,22,20,19,17,16,0,0,0] [2,4,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N075

namespace EFLM36Bulk.D003N076
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g305,[8,5,6,9,7,1,3,0,2,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false]] 10 [35,32,22,21,18,17,16,0,0,0] [2,4,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N076

namespace EFLM36Bulk.D003N077
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [35,32,22,21,19,16,16,0,0,0] [2,4,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N077

namespace EFLM36Bulk.D003N078
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[5,8,9,6,7,1,0,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T037.g305,[5,8,9,6,7,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[6,8,9,5,7,2,0,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T047.g387,[0,8,9,1,7,4,6,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[0,8,9,1,7,4,6,3,2,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[8,6,0,9,7,3,1,2,4,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[6,8,9,0,7,3,2,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[8,0,1,9,7,4,3,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T037.g306,[5,8,9,2,7,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[0,8,9,1,7,4,6,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[8,0,1,9,7,4,3,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[0,8,9,1,7,4,6,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[6,8,9,0,7,3,2,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[8,0,1,9,7,4,3,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[0,8,9,2,7,4,6,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,33,22,20,18,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N078

namespace EFLM36Bulk.D003N079
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[6,8,9,5,7,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[0,8,9,1,7,4,6,3,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g400,[8,0,2,9,7,4,3,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g389,[8,0,2,9,7,4,3,6,1,5,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false]] 10 [35,33,22,20,19,16,16,0,0,0] [2,3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N079

namespace EFLM36Bulk.D003N080
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g309,[6,8,9,5,7,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[8,0,1,9,7,4,5,6,3,2,10,11,12]⟩,⟨EFLM36Tree.T044.g363,[8,6,0,9,7,3,4,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T043.g358,[6,8,9,1,7,2,3,5,0,4,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [35,33,22,21,18,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N080

namespace EFLM36Bulk.D003N083
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g296,[6,9,8,5,7,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[6,9,8,5,7,0,2,4,1,3,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[6,9,8,7,5,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false]] 10 [34,34,20,20,19,17,17,0,0,0] [3,3,1,1,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N083

namespace EFLM36Bulk.D003N084
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g295,[6,9,8,5,7,3,2,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[6,9,8,5,7,3,2,1,0,4,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[6,9,8,7,5,3,2,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[6,9,8,7,5,3,2,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [34,34,21,20,18,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N084

namespace EFLM36Bulk.D003N085
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g303,[6,9,8,5,7,3,2,4,1,0,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[6,9,8,7,5,3,2,4,1,0,10,11,12]⟩]
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false]] 10 [34,34,21,20,19,17,16,0,0,0] [3,3,0,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N085
