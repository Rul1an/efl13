module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T058
@[expose] public section

namespace EFLM36Bulk.D003N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g267,[8,0,7,9,6,4,1,2,5,3,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [35,32,21,20,20,19,16,0,0,0] [2,4,0,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N028

namespace EFLM36Bulk.D003N029
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[8,0,6,9,7,1,2,3,5,4,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,32,21,21,20,18,16,0,0,0] [2,4,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N029

namespace EFLM36Bulk.D003N030
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g268,[8,0,9,7,6,1,2,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T032.g269,[6,9,0,7,8,1,2,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[8,0,9,7,6,4,1,2,5,3,10,11,12]⟩,⟨EFLM36Tree.T035.g287,[8,0,9,6,7,1,2,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[7,9,0,4,8,2,1,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T045.g373,[7,9,0,4,8,2,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[7,9,6,0,8,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[8,0,9,7,6,2,3,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[7,9,0,6,8,2,1,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[7,9,0,6,8,2,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[8,2,9,7,0,3,4,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[7,9,0,5,8,1,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false]] 10 [35,33,20,20,20,18,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N030

namespace EFLM36Bulk.D003N031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T033.g271,[6,9,0,7,8,1,2,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[7,9,0,6,8,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[8,0,7,9,6,2,3,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[7,9,0,6,8,2,3,1,4,5,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,33,20,20,20,19,16,0,0,0] [2,3,1,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N031

namespace EFLM36Bulk.D003N032
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[8,0,9,7,6,4,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T035.g288,[7,9,0,6,8,5,1,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[7,9,6,0,8,2,1,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[7,9,6,0,8,2,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[8,2,7,9,0,3,4,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[7,9,5,0,8,1,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[7,9,6,0,8,2,3,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[7,9,6,0,8,2,4,1,3,5,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[7,9,6,0,8,2,4,3,5,1,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [35,33,21,20,20,18,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N032

namespace EFLM36Bulk.D003N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g315,[7,9,8,6,5,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[7,9,8,5,6,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[7,9,8,5,6,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [34,34,21,20,20,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N035

namespace EFLM36Bulk.D003N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g328,[7,9,8,6,5,3,4,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[7,9,8,5,6,3,4,1,2,0,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [34,34,21,21,20,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N036

namespace EFLM36Bulk.D003N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g332,[7,9,8,5,6,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [34,34,21,21,21,16,16,0,0,0] [3,3,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N037

namespace EFLM36Bulk.D003N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g332,[7,9,5,6,8,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[7,9,6,5,8,1,3,4,0,2,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[7,9,6,5,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[8,9,6,0,7,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[8,9,7,0,6,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g412,[8,9,6,0,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[8,9,7,0,6,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[8,9,7,0,6,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [35,34,20,20,20,17,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N038

namespace EFLM36Bulk.D003N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g328,[7,9,5,6,8,1,3,4,0,2,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[7,9,5,6,8,0,2,4,1,3,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[8,9,7,0,6,3,1,5,2,4,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[8,9,7,0,6,3,2,5,1,4,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[8,9,6,0,7,3,4,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[8,9,7,0,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[8,9,6,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[8,9,6,0,7,3,4,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[8,9,6,1,7,2,5,3,0,4,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [35,34,21,20,20,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N039

namespace EFLM36Bulk.D003N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g315,[7,9,5,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[8,9,6,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[8,9,6,0,7,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[8,9,6,0,7,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [35,34,21,21,20,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N040

namespace EFLM36Bulk.D003N041
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[8,9,0,6,7,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[8,9,0,7,6,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[8,9,0,7,6,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[8,9,0,6,7,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[8,9,0,7,6,3,2,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[8,9,0,7,6,4,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[8,9,0,6,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[8,9,0,6,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[8,9,0,6,7,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[8,9,7,0,3,4,2,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[8,9,7,0,3,2,5,4,1,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[8,9,0,7,3,4,2,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[8,9,0,7,3,2,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[8,9,7,1,5,2,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[8,9,7,1,5,2,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[8,9,7,1,5,2,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[8,9,0,3,7,4,2,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[8,9,0,3,7,2,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[8,9,0,4,7,3,1,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[8,9,7,5,1,2,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[8,9,7,5,1,2,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[8,9,7,5,1,2,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[8,9,0,7,4,3,1,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[8,9,7,5,0,1,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [35,35,20,20,20,17,16,0,0,0] [2,2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N041
