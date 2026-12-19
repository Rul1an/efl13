module
public import EFL13.M36Bulk.H09B027
public import EFL13.M36Bulk.H09B028
public import EFL13.M36Bulk.H09B029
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

namespace EFLM36Bulk.D003N398
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g332,[9,5,6,7,8,0,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T054.g446,[9,6,7,8,0,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,36,19,19,16,16,16,0,0,0] [3,3,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N398

namespace EFLM36Bulk.D003N399
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,36,18,18,17,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N400.done,EFLM36Bulk.D003N401.done,EFLM36Bulk.D003N402.done,EFLM36Bulk.D003N403.done,EFLM36Bulk.D003N404.done,EFLM36Bulk.D003N405.done,EFLM36Bulk.D003N406.done,EFLM36Bulk.D003N407.done,True.intro⟩
end EFLM36Bulk.D003N399

namespace EFLM36Bulk.D003N408
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g414,[9,7,0,6,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[9,6,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[9,6,0,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[9,7,5,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[9,7,5,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[9,5,7,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[9,6,7,1,8,2,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[9,0,7,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,36,19,18,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N408

namespace EFLM36Bulk.D003N409
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g411,[2,8,9,6,7,5,4,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[2,8,9,6,7,4,5,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[2,8,9,6,7,1,5,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[2,8,9,6,7,0,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[2,6,9,8,7,3,0,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[2,6,9,8,7,3,0,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[2,7,9,8,6,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[2,6,9,8,7,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[2,6,9,7,8,3,0,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[2,6,9,7,8,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[2,7,9,6,8,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[2,6,9,7,8,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[2,6,9,7,8,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[4,8,9,7,0,2,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,8,9,5,7,3,4,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,8,9,7,5,3,4,0,1,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,8,9,5,7,4,3,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,8,9,7,5,4,3,0,1,6,10,11,12]⟩,⟨EFLM36Tree.T051.g419,[2,8,9,5,7,0,4,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[2,8,9,6,7,4,1,3,0,5,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,8,9,7,6,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,8,9,6,7,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[1,8,9,6,7,2,3,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,37,18,18,16,16,16,0,0,0] [2,2,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N409

namespace EFLM36Bulk.D003N411
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,36,18,17,17,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N412.done,EFLM36Bulk.D003N413.done,EFLM36Bulk.D003N414.done,EFLM36Bulk.D003N415.done,EFLM36Bulk.D003N416.done,EFLM36Bulk.D003N417.done,EFLM36Bulk.D003N418.done,EFLM36Bulk.D003N419.done,True.intro⟩
end EFLM36Bulk.D003N411

namespace EFLM36Bulk.D003N420
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g414,[9,0,7,6,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[9,5,7,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[9,5,7,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[9,7,5,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[9,7,6,1,8,2,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[9,7,0,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,36,19,17,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N420

namespace EFLM36Bulk.D003N421
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,37,18,17,16,16,16,0,0,0] [2,2,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N422.done,EFLM36Bulk.D003N423.done,EFLM36Bulk.D003N424.done,EFLM36Bulk.D003N425.done,EFLM36Bulk.D003N426.done,EFLM36Bulk.D003N427.done,EFLM36Bulk.D003N428.done,True.intro⟩
end EFLM36Bulk.D003N421

namespace EFLM36Bulk.D003N429
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[9,7,0,1,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[9,7,1,0,8,4,3,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[9,7,0,5,8,4,2,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[9,0,7,8,2,4,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g469,[9,1,7,8,2,4,5,0,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,37,19,16,16,16,16,0,0,0] [2,2,0,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N429

namespace EFLM36Bulk.D003N430
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g433,[9,7,1,5,8,0,6,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[9,7,1,5,8,3,6,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,7,5,1,8,0,2,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[9,7,5,1,8,3,2,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[9,7,5,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[9,5,7,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[9,5,7,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[9,5,7,0,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[9,5,0,7,8,1,4,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,7,0,3,8,1,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[9,7,0,4,8,3,5,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[9,0,7,3,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[9,0,7,4,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T051.g419,[2,5,7,9,8,1,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,5,7,9,8,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,7,5,9,8,0,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[4,7,0,9,8,1,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,7,6,9,8,1,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,6,7,9,8,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[1,6,7,9,8,2,3,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,36,18,17,16,16,16,0,0,0] [1,3,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N430

namespace EFLM36Bulk.D003N431
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T058.g471,[9,0,3,7,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[9,0,4,7,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[2,6,7,9,8,3,4,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,36,19,16,16,16,16,0,0,0] [1,3,0,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N431

namespace EFLM36Bulk.D003N432
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T051.g419,[2,5,9,7,8,1,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,5,9,7,8,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,7,9,5,8,0,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[4,7,9,0,8,1,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,7,9,6,8,1,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,6,9,7,8,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[1,6,9,7,8,2,3,0,4,5,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[2,6,9,7,8,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T052.g430,[0,7,4,9,8,2,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g468,[1,7,4,9,8,2,5,0,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g437,[0,7,4,9,8,3,1,5,6,2,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,37,18,16,16,16,16,0,0,0] [1,2,1,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N432

namespace EFLM36Bulk.D003N434
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g411,[2,9,8,6,7,5,4,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[2,9,8,6,7,4,5,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[2,9,8,6,7,1,5,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[2,9,8,6,7,0,1,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[2,9,6,8,7,3,0,1,5,4,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[2,9,6,8,7,3,0,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[2,9,7,8,6,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[2,9,6,8,7,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g411,[2,9,6,7,8,3,0,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g410,[2,9,6,7,8,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[2,9,7,6,8,3,0,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g317,[2,9,6,7,8,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T038.g316,[2,9,6,7,8,3,4,0,1,5,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[4,9,8,7,0,2,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,9,8,5,7,3,4,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,9,8,7,5,3,4,0,1,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,9,8,5,7,4,3,1,0,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[2,9,8,7,5,4,3,0,1,6,10,11,12]⟩,⟨EFLM36Tree.T051.g419,[2,9,8,5,7,0,4,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T054.g445,[2,9,8,6,7,4,1,3,0,5,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,9,8,7,6,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[2,9,8,6,7,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[1,9,8,6,7,2,3,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,38,17,17,16,16,16,0,0,0] [2,2,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N434
