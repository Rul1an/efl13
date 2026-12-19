module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N344
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g357,[7,9,0,6,8,1,5,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[0,5,9,8,7,6,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[9,7,1,0,8,2,3,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[5,0,9,8,7,1,6,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[7,9,1,0,8,3,2,5,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[6,0,9,8,7,2,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[6,0,9,8,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [66,40,36,34,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N344

namespace EFLM36Bulk.D003N345
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g406,[9,7,2,0,8,5,3,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[7,9,2,0,8,3,5,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[6,0,9,8,7,2,4,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [66,40,36,35,33,32,0,0,0] [3,1,1,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N345

namespace EFLM36Bulk.D003N346
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g348,[9,7,0,6,8,5,2,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[6,0,9,8,7,2,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[6,0,9,8,7,2,4,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [66,40,37,34,33,32,0,0,0] [3,1,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N346

namespace EFLM36Bulk.D003N347
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g388,[6,0,9,8,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [66,40,37,35,32,32,0,0,0] [3,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N347

namespace EFLM36Bulk.D003N348
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g348,[7,9,0,6,8,2,5,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[0,6,9,8,7,4,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[0,6,9,8,7,4,2,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [66,41,36,34,33,32,0,0,0] [3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N348

namespace EFLM36Bulk.D003N349
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g388,[0,6,9,8,7,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false]] 9 [66,41,36,35,32,32,0,0,0] [3,0,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N349

namespace EFLM36Bulk.D003N350
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g384,[6,0,9,8,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [66,41,37,34,32,32,0,0,0] [3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N350

namespace EFLM36Bulk.D003N351
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T044.g364,[7,9,2,0,8,1,3,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[9,7,2,0,8,3,1,6,4,5,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[7,9,2,0,8,1,5,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[7,9,0,2,8,1,3,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T044.g364,[9,7,0,2,8,3,1,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T044.g365,[7,9,0,2,8,1,5,4,6,3,10,11,12]⟩,⟨EFLM36Tree.T044.g366,[7,9,0,1,8,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T046.g378,[9,7,4,2,8,5,3,0,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[9,7,0,2,8,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[9,7,2,0,8,3,4,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[9,7,2,1,8,4,3,6,5,0,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[9,7,1,2,8,4,3,5,6,0,10,11,12]⟩,⟨EFLM36Tree.T046.g378,[7,9,4,2,8,3,5,0,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[7,9,0,2,8,4,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T037.g307,[7,9,2,0,8,4,3,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[7,9,2,1,8,3,4,6,5,0,10,11,12]⟩,⟨EFLM36Tree.T048.g396,[7,9,1,2,8,3,4,5,6,0,10,11,12]⟩,⟨EFLM36Tree.T056.g462,[0,4,8,9,1,5,6,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [67,40,36,34,33,32,0,0,0] [2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N351

namespace EFLM36Bulk.D003N352
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g354,[7,9,2,3,8,0,5,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T043.g353,[7,9,2,3,8,0,4,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[9,7,0,1,8,3,4,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T038.g311,[7,9,0,1,8,4,3,5,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [67,40,36,35,32,32,0,0,0] [2,1,1,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N352

namespace EFLM36Bulk.D003N353
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[9,7,2,0,8,5,4,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[9,7,2,0,8,3,4,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[9,7,1,0,8,3,4,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[5,0,9,8,6,1,4,3,2,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [67,40,37,34,32,32,0,0,0] [2,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N353

namespace EFLM36Bulk.D003N354
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T043.g352,[7,9,2,0,8,4,5,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[7,9,2,0,8,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[7,9,1,0,8,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[0,5,9,8,6,4,1,3,2,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [67,41,36,34,32,32,0,0,0] [2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N354

namespace EFLM36Bulk.D003N364
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g330,[0,9,7,6,8,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[0,9,6,7,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[0,9,7,6,8,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[1,9,6,7,8,5,2,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[0,9,6,7,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [68,40,34,34,33,33,0,0,0] [3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N364
