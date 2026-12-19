module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N217
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g351,[2,8,9,7,0,6,1,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[2,8,9,7,0,6,3,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[2,8,7,9,0,6,1,5,4,3,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[2,8,7,9,0,6,3,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[2,8,7,9,0,6,4,5,1,3,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[2,8,9,7,0,6,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[2,8,7,9,0,6,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g354,[2,8,7,9,3,6,1,4,0,5,10,11,12]⟩,⟨EFLM36Tree.T043.g354,[2,8,7,9,3,6,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T043.g353,[2,8,7,9,3,6,1,5,0,4,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,false,false,false,false,true,false,false,false]] 9 [71,40,36,36,34,33,0,0,0] [1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N217

namespace EFLM36Bulk.D003N218
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T057.g467,[8,1,0,3,9,2,4,7,6,5,10,11,12]⟩,⟨EFLM36Tree.T054.g440,[8,1,0,4,9,2,6,7,5,3,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[9,6,0,4,8,3,2,1,5,7,10,11,12]⟩,⟨EFLM36Tree.T038.g312,[0,8,7,9,1,5,2,3,4,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [71,40,36,36,35,32,0,0,0] [1,1,1,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N218

namespace EFLM36Bulk.D003N219
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T046.g378,[4,8,9,7,2,0,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[2,8,9,7,0,6,4,1,3,5,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[0,8,9,7,2,5,4,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[9,6,0,5,8,3,1,2,4,7,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[2,8,9,7,1,6,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[0,8,9,7,1,5,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [71,40,37,36,34,32,0,0,0] [1,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N219

namespace EFLM36Bulk.D003N220
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[0,8,9,7,2,4,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[0,8,9,7,2,4,1,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[0,8,9,7,2,4,1,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[0,8,9,7,1,4,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[0,8,9,7,1,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [71,41,36,36,34,32,0,0,0] [1,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N220

namespace EFLM36Bulk.D003N239
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g288,[9,6,0,7,8,4,1,2,5,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,false,true,false,true,true,false,false,false]] 9 [66,40,37,36,35,33,0,0,0] [3,1,0,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N239

namespace EFLM36Bulk.D003N240
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[0,6,9,8,7,5,1,2,4,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,false,true,true,false,true,false,false,false]] 9 [66,40,37,37,34,33,0,0,0] [3,1,0,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N240

namespace EFLM36Bulk.D003N241
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false]] 9 [66,40,37,37,35,32,0,0,0] [3,1,0,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N241

namespace EFLM36Bulk.D003N242
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g287,[9,6,0,7,8,4,1,2,5,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,true,false,false,false]] 9 [66,41,36,36,35,33,0,0,0] [3,0,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N242

namespace EFLM36Bulk.D003N243
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g270,[9,7,0,6,8,3,1,4,5,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,true,false,false,false]] 9 [66,41,37,36,34,33,0,0,0] [3,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N243

namespace EFLM36Bulk.D003N244
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,false,true,false,false,false,false]] 9 [66,41,37,36,35,32,0,0,0] [3,0,0,1,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N244

namespace EFLM36Bulk.D003N245
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false]] 9 [66,41,37,37,34,32,0,0,0] [3,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N245

namespace EFLM36Bulk.D003N246
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g400,[9,7,2,0,8,5,3,1,6,4,10,11,12]⟩,⟨EFLM36Tree.T039.g324,[9,7,1,0,8,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T047.g389,[9,7,2,0,8,3,1,5,6,4,10,11,12]⟩,⟨EFLM36Tree.T040.g327,[9,7,1,0,8,4,3,2,5,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[true,false,false,false,true,true,false,false,false]] 9 [67,40,36,36,35,33,0,0,0] [2,1,1,1,0,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N246
