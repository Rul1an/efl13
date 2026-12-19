module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N303
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T046.g378,[4,9,7,8,2,0,5,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[0,9,7,8,2,5,3,4,1,6,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[2,9,7,8,0,6,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[2,9,7,8,1,6,4,3,5,0,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[9,0,5,6,8,3,4,1,2,7,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[0,9,7,8,1,5,3,4,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false]] 9 [71,40,36,35,33,32,0,0,0] [1,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N303

namespace EFLM36Bulk.D003N304
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T046.g378,[4,7,9,8,2,0,3,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[0,7,9,8,2,5,4,3,1,6,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[2,7,9,8,0,6,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[2,7,9,8,1,6,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[9,5,0,6,8,3,1,4,2,7,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[0,7,9,8,1,5,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false]] 9 [71,40,37,34,33,32,0,0,0] [1,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N304

namespace EFLM36Bulk.D003N305
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T056.g462,[8,0,4,1,9,2,5,6,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false]] 9 [71,40,37,35,32,32,0,0,0] [1,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N305

namespace EFLM36Bulk.D003N306
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T044.g364,[0,9,7,8,2,4,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[0,7,9,8,2,4,1,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[0,7,9,8,2,4,1,5,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g366,[0,7,9,8,1,4,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[1,9,7,8,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[1,7,9,8,0,5,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false]] 9 [71,41,36,34,33,32,0,0,0] [1,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N306

namespace EFLM36Bulk.D003N307
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g396,[1,9,7,8,2,5,4,3,6,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false]] 9 [71,41,36,35,32,32,0,0,0] [1,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N307

namespace EFLM36Bulk.D003N308
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T048.g396,[1,7,9,8,2,5,3,4,6,0,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false]] 9 [71,41,37,34,32,32,0,0,0] [1,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N308

namespace EFLM36Bulk.D003N312
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T039.g323,[0,9,5,8,7,6,2,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T043.g357,[7,0,9,6,8,1,4,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[9,1,7,0,8,2,5,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[5,9,0,8,7,1,2,6,3,4,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[6,9,0,8,7,2,5,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[7,1,9,0,8,3,5,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[6,9,0,8,7,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [68,40,36,34,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N312

namespace EFLM36Bulk.D003N313
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g348,[9,0,7,6,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[6,9,0,8,7,2,5,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[6,9,0,8,7,2,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [68,40,36,35,33,32,0,0,0] [3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N313

namespace EFLM36Bulk.D003N314
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g406,[9,2,7,0,8,5,6,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[7,2,9,0,8,3,6,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[6,9,0,8,7,2,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [68,40,37,34,33,32,0,0,0] [3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N314

namespace EFLM36Bulk.D003N315
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g388,[6,9,0,8,7,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [68,40,37,35,32,32,0,0,0] [3,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N315

namespace EFLM36Bulk.D003N316
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g399,[0,9,6,8,7,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[7,0,9,6,8,2,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[0,9,6,8,7,4,3,2,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [68,41,36,34,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N316

namespace EFLM36Bulk.D003N317
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g384,[6,9,0,8,7,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [68,41,36,35,32,32,0,0,0] [3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N317
