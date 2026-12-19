module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T038
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T050
public import EFL13.M36Tree.T051
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T055
public import EFL13.M36Tree.T056
public import EFL13.M36Tree.T057
public import EFL13.M36Tree.T058
@[expose] public section

namespace EFLM36Bulk.D003N383
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T058.g471,[0,9,3,7,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[0,9,4,7,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[6,2,7,9,8,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,34,21,16,16,16,16,0,0,0] [1,3,0,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N383

namespace EFLM36Bulk.D003N384
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g419,[5,2,9,7,8,1,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[5,2,9,7,8,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[7,2,9,5,8,0,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[7,4,9,0,8,1,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[7,2,9,6,8,1,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[6,2,9,7,8,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[6,1,9,7,8,2,3,0,4,5,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[6,2,9,7,8,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T052.g430,[7,0,4,9,8,2,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g468,[7,1,4,9,8,2,5,0,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g437,[7,0,4,9,8,3,1,5,6,2,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,35,20,16,16,16,16,0,0,0] [1,2,1,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N384

namespace EFLM36Bulk.D003N387
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g315,[9,7,8,6,5,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[9,7,8,5,6,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[9,7,8,5,6,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false]] 10 [36,36,19,18,18,17,17,0,0,0] [3,3,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N387

namespace EFLM36Bulk.D003N388
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g328,[9,7,8,6,5,3,4,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[9,7,8,5,6,3,4,1,2,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false]] 10 [36,36,19,19,18,17,16,0,0,0] [3,3,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N388

namespace EFLM36Bulk.D003N389
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g332,[9,7,8,5,6,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] 10 [36,36,19,19,19,16,16,0,0,0] [3,3,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N389

namespace EFLM36Bulk.D003N390
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g332,[9,7,5,6,8,2,3,4,0,1,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[9,7,6,5,8,1,3,4,0,2,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[9,7,6,5,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[9,8,6,0,7,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[9,8,7,0,6,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g412,[9,8,6,0,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,8,7,0,6,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,8,7,0,6,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false]] 10 [37,36,18,18,18,17,17,0,0,0] [2,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N390

namespace EFLM36Bulk.D003N391
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g328,[9,7,5,6,8,1,3,4,0,2,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[9,7,5,6,8,0,2,4,1,3,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[9,8,7,0,6,3,1,5,2,4,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[9,8,7,0,6,3,2,5,1,4,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[9,8,6,0,7,3,4,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,8,7,0,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[9,8,6,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,8,6,0,7,3,4,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[9,8,6,1,7,2,5,3,0,4,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false]] 10 [37,36,19,18,18,17,16,0,0,0] [2,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N391

namespace EFLM36Bulk.D003N392
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g315,[9,7,5,6,8,0,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[9,8,6,0,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,8,6,0,7,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,8,6,0,7,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] 10 [37,36,19,19,18,16,16,0,0,0] [2,3,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N392

namespace EFLM36Bulk.D003N393
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g408,[9,8,0,6,7,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[9,8,0,7,6,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[9,8,0,7,6,3,1,5,4,2,10,11,12]⟩,⟨EFLM36Tree.T040.g329,[9,8,0,6,7,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[9,8,0,7,6,3,2,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,8,0,7,6,4,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[9,8,0,6,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T050.g414,[9,8,0,6,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T040.g330,[9,8,0,6,7,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,8,7,0,3,4,2,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,8,7,0,3,2,5,4,1,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,8,0,7,3,4,2,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,8,0,7,3,2,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,8,7,1,5,2,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,8,7,1,5,2,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[9,8,7,1,5,2,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,8,0,3,7,4,2,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,8,0,3,7,2,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[9,8,0,4,7,3,1,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,8,7,5,1,2,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,8,7,5,1,2,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[9,8,7,5,1,2,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[9,8,0,7,4,3,1,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[9,8,7,5,0,1,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false]] 10 [37,37,18,18,18,17,16,0,0,0] [2,2,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N393

namespace EFLM36Bulk.D003N394
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g412,[9,8,0,6,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,8,0,7,6,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,8,0,7,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T051.g415,[9,8,0,6,7,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T051.g416,[9,8,1,6,7,5,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T050.g413,[9,8,0,6,7,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,8,5,7,1,2,3,4,0,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,8,5,7,1,2,4,3,0,6,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[9,8,5,7,1,2,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[9,8,7,0,4,3,1,2,5,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[9,8,5,7,0,1,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[9,8,5,0,7,1,4,3,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] 10 [37,37,19,18,18,16,16,0,0,0] [2,2,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N394

namespace EFLM36Bulk.D003N396
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T038.g315,[9,5,6,8,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T038.g314,[9,5,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T038.g315,[9,5,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[9,8,6,5,7,0,4,1,3,2,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[9,5,8,6,7,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[9,7,5,8,6,3,0,2,1,4,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[9,7,0,8,6,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[9,0,7,6,8,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[9,5,8,7,6,1,0,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[9,0,7,8,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[9,6,8,5,7,1,3,0,4,2,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[9,5,7,8,6,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[9,7,5,6,8,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T052.g424,[9,5,7,6,8,1,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g454,[9,7,0,6,8,2,3,4,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,36,18,18,17,17,16,0,0,0] [3,3,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N396

namespace EFLM36Bulk.D003N397
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g328,[9,5,6,8,7,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T040.g328,[9,5,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T054.g446,[9,8,0,6,7,4,1,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[9,7,5,8,6,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[9,5,7,8,6,2,1,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[9,5,7,8,6,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[9,7,5,6,8,2,0,1,3,4,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[9,7,6,8,5,2,1,3,4,0,10,11,12]⟩,⟨EFLM36Tree.T052.g426,[9,5,7,6,8,2,1,0,3,4,10,11,12]⟩,⟨EFLM36Tree.T055.g448,[9,7,6,5,8,2,1,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T051.g418,[9,5,7,6,8,2,1,3,0,4,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [36,36,19,18,17,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N397
