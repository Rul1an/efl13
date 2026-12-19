module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
@[expose] public section

namespace EFLM36Bulk.D003N184
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g304,[9,7,6,5,8,3,2,0,4,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] 10 [36,33,21,19,18,18,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N184

namespace EFLM36Bulk.D003N185
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[9,6,7,0,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T035.g288,[9,7,6,0,8,4,1,5,3,2,10,11,12]⟩,⟨EFLM36Tree.T033.g271,[9,6,7,0,8,5,1,2,3,4,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,false,false,true,false,false,false]] 10 [37,32,20,19,18,18,17,0,0,0] [2,4,1,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N185

namespace EFLM36Bulk.D003N186
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[0,8,6,9,7,5,1,2,3,4,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false]] 10 [37,32,20,19,19,18,16,0,0,0] [2,4,1,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N186

namespace EFLM36Bulk.D003N187
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g268,[0,8,7,9,6,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T032.g269,[0,8,7,9,6,5,4,2,3,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,true,false,false,false,true,false,false,false]] 10 [37,32,21,18,18,18,17,0,0,0] [2,4,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N187

namespace EFLM36Bulk.D003N188
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g267,[0,8,7,9,6,5,4,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [37,32,21,19,18,18,16,0,0,0] [2,4,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N188

namespace EFLM36Bulk.D003N189
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[9,6,0,7,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T035.g287,[0,8,9,6,7,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T032.g268,[0,8,9,7,6,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[0,8,9,7,6,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T045.g373,[9,7,0,4,8,5,2,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[9,7,0,4,8,3,2,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[9,7,0,6,8,5,2,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[9,7,0,5,8,2,1,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[9,7,0,6,8,3,2,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[2,8,9,7,0,6,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[9,7,6,0,8,4,3,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[0,8,9,7,6,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false]] 10 [37,33,20,18,18,18,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N189

namespace EFLM36Bulk.D003N190
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g288,[9,7,0,6,8,4,5,1,3,2,10,11,12]⟩,⟨EFLM36Tree.T032.g269,[0,8,9,7,6,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[9,7,6,0,8,5,2,3,1,4,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[9,7,5,0,8,2,1,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[9,7,6,0,8,3,2,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[2,8,7,9,0,6,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[9,7,6,0,8,5,2,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[9,7,6,0,8,3,2,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[9,7,6,0,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] 10 [37,33,20,19,18,18,16,0,0,0] [2,3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N190

namespace EFLM36Bulk.D003N191
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T033.g271,[9,6,0,7,8,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[9,7,0,6,8,4,3,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[0,8,7,9,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[9,7,0,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [37,33,21,18,18,18,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N191

namespace EFLM36Bulk.D003N194
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[9,6,7,5,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T039.g326,[9,5,7,6,8,4,1,0,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g304,[9,5,7,6,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T039.g321,[9,5,7,6,8,2,1,0,3,4,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,false,true,false,true,true,false,false,false]] 10 [36,34,20,19,18,17,17,0,0,0] [3,3,1,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N194

namespace EFLM36Bulk.D003N195
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g313,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T037.g309,[9,5,7,6,8,3,0,1,4,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false]] 10 [36,34,20,19,19,17,16,0,0,0] [3,3,1,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N195

namespace EFLM36Bulk.D003N196
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g310,[9,6,7,5,8,4,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[9,6,7,5,8,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T040.g331,[9,0,7,1,8,4,5,6,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [36,34,21,18,18,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N196

namespace EFLM36Bulk.D003N197
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g305,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[9,5,7,6,8,4,1,0,3,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [36,34,21,19,18,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N197
