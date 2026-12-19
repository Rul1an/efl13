module
public import EFL13.M36Bulk.H09B025
public import EFL13.M36Bulk.H09B026
public import EFL13.M36Bulk.H09B027
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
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

namespace EFLM36Bulk.D003N343
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [38,33,20,18,17,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N344.done,EFLM36Bulk.D003N345.done,EFLM36Bulk.D003N346.done,EFLM36Bulk.D003N347.done,EFLM36Bulk.D003N348.done,EFLM36Bulk.D003N349.done,EFLM36Bulk.D003N350.done,EFLM36Bulk.D003N351.done,EFLM36Bulk.D003N352.done,EFLM36Bulk.D003N353.done,EFLM36Bulk.D003N354.done,True.intro⟩
end EFLM36Bulk.D003N343

namespace EFLM36Bulk.D003N355
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g347,[9,7,0,6,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[6,0,9,8,7,2,4,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[6,0,9,8,7,2,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[9,7,0,2,8,5,4,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[9,7,0,2,8,3,4,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[9,7,0,1,8,3,4,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[5,0,8,9,6,1,4,3,2,7,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[7,9,1,0,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,33,20,19,16,16,16,0,0,0] [2,3,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N355

namespace EFLM36Bulk.D003N356
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g347,[7,9,0,6,8,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[0,6,9,8,7,4,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[0,6,9,8,7,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[7,9,0,2,8,4,5,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[7,9,0,2,8,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[7,9,0,1,8,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[0,5,8,9,6,4,1,3,2,7,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[7,9,0,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,33,21,18,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N356

namespace EFLM36Bulk.D003N357
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g404,[9,6,7,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[6,9,7,0,8,2,5,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[6,7,9,0,8,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[6,7,0,9,8,2,3,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[9,0,6,7,8,3,4,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[9,6,0,7,8,3,2,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[6,9,0,7,8,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[7,1,5,9,8,0,6,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[7,1,5,9,8,3,6,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[7,5,1,9,8,0,2,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[7,5,1,9,8,3,2,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[7,5,0,9,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[5,7,1,9,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[5,7,1,9,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[5,7,0,9,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[5,0,7,9,8,1,4,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [39,32,20,18,17,16,16,0,0,0] [1,4,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N357

namespace EFLM36Bulk.D003N358
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g405,[9,6,7,0,8,3,2,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[7,0,3,9,8,1,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[7,0,4,9,8,3,5,1,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,32,20,19,16,16,16,0,0,0] [1,4,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N358

namespace EFLM36Bulk.D003N359
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T049.g405,[6,9,7,0,8,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[0,7,3,9,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[0,7,4,9,8,5,3,1,2,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,32,21,18,16,16,16,0,0,0] [1,4,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N359

namespace EFLM36Bulk.D003N360
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g433,[7,1,9,5,8,0,6,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[7,1,9,5,8,3,6,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[7,5,9,1,8,0,2,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[7,5,9,1,8,3,2,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[7,5,9,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[5,7,9,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[5,7,9,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[5,7,9,0,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[5,0,9,7,8,1,4,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[7,0,9,3,8,1,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[7,0,9,4,8,3,5,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[0,7,9,3,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[0,7,9,4,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T051.g419,[5,7,2,9,8,1,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[5,7,2,9,8,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[7,5,2,9,8,0,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[7,0,4,9,8,1,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[7,6,2,9,8,1,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[6,7,2,9,8,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[6,7,1,9,8,2,3,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,33,20,18,16,16,16,0,0,0] [1,3,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N360

namespace EFLM36Bulk.D003N363
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,34,20,17,17,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N364.done,EFLM36Bulk.D003N365.done,EFLM36Bulk.D003N366.done,EFLM36Bulk.D003N367.done,EFLM36Bulk.D003N368.done,EFLM36Bulk.D003N369.done,EFLM36Bulk.D003N370.done,EFLM36Bulk.D003N371.done,True.intro⟩
end EFLM36Bulk.D003N363

namespace EFLM36Bulk.D003N372
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T050.g414,[0,9,7,6,8,4,1,2,3,5,10,11,12]⟩,⟨EFLM36Tree.T050.g409,[0,9,6,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T050.g408,[0,9,6,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T052.g428,[5,9,7,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g420,[5,9,7,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T052.g429,[7,9,5,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g450,[7,9,6,1,8,2,3,5,4,0,10,11,12]⟩,⟨EFLM36Tree.T056.g457,[7,9,0,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,34,21,17,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N372

namespace EFLM36Bulk.D003N373
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,35,20,17,16,16,16,0,0,0] [2,2,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N374.done,EFLM36Bulk.D003N375.done,EFLM36Bulk.D003N376.done,EFLM36Bulk.D003N377.done,EFLM36Bulk.D003N378.done,EFLM36Bulk.D003N379.done,EFLM36Bulk.D003N380.done,True.intro⟩
end EFLM36Bulk.D003N373

namespace EFLM36Bulk.D003N381
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[7,9,0,1,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[7,9,1,0,8,4,3,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[7,9,0,5,8,4,2,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[0,9,7,8,2,4,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g469,[1,9,7,8,2,4,5,0,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,35,21,16,16,16,16,0,0,0] [2,2,0,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N381

namespace EFLM36Bulk.D003N382
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g433,[7,9,1,5,8,0,6,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[7,9,1,5,8,3,6,2,0,4,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[7,9,5,1,8,0,2,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[7,9,5,1,8,3,2,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[7,9,5,0,8,2,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g433,[5,9,7,1,8,2,0,6,4,3,10,11,12]⟩,⟨EFLM36Tree.T051.g421,[5,9,7,1,8,2,3,6,0,4,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[5,9,7,0,8,1,2,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g453,[5,9,0,7,8,1,4,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[7,9,0,3,8,1,6,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[7,9,0,4,8,3,5,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T058.g471,[0,9,7,3,8,6,1,4,2,5,10,11,12]⟩,⟨EFLM36Tree.T054.g444,[0,9,7,4,8,5,3,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T051.g419,[5,2,7,9,8,1,3,0,4,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[5,2,7,9,8,1,0,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T052.g427,[7,2,5,9,8,0,1,4,3,6,10,11,12]⟩,⟨EFLM36Tree.T056.g456,[7,4,0,9,8,1,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[7,2,6,9,8,1,3,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T055.g449,[6,2,7,9,8,3,1,4,5,0,10,11,12]⟩,⟨EFLM36Tree.T054.g441,[6,1,7,9,8,2,3,0,4,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,34,20,17,16,16,16,0,0,0] [1,3,1,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N382
