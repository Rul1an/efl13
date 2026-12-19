module
public import EFL13.M36Bulk.H10B055
public import EFL13.M36Bulk.H10B056
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T022
public import EFL13.M36Tree.T023
public import EFL13.M36Tree.T024
public import EFL13.M36Tree.T025
public import EFL13.M36Tree.T026
public import EFL13.M36Tree.T027
public import EFL13.M36Tree.T028
public import EFL13.M36Tree.T029
public import EFL13.M36Tree.T030
public import EFL13.M36Tree.T031
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T034
public import EFL13.M36Tree.T041
@[expose] public section

namespace EFLM36Bulk.D009N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T023.g192,[9,6,7,8,1,3,4,5,0,2,10,11,12]⟩,⟨EFLM36Tree.T022.g187,[9,6,7,8,1,3,4,5,0,2,10,11,12]⟩,⟨EFLM36Tree.T028.g235,[9,7,6,8,3,4,0,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T034.g282,[9,0,1,8,5,3,4,2,6,7,10,11,12]⟩,⟨EFLM36Tree.T027.g227,[9,6,7,8,2,4,0,5,1,3,10,11,12]⟩,⟨EFLM36Tree.T033.g275,[9,0,7,8,5,3,4,1,6,2,10,11,12]⟩,⟨EFLM36Tree.T033.g275,[9,7,0,8,3,5,4,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T034.g280,[9,0,7,8,5,2,3,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T028.g238,[9,6,7,8,2,3,4,5,1,0,10,11,12]⟩,⟨EFLM36Tree.T027.g230,[9,6,7,8,2,3,4,5,1,0,10,11,12]⟩,⟨EFLM36Tree.T033.g277,[9,0,7,8,5,2,3,4,6,1,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false,false]] 11 [18,17,11,10,10,10,9,8,0,0,0] [3,3,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N008

namespace EFLM36Bulk.D009N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T022.g185,[9,6,7,8,0,1,4,5,2,3,10,11,12]⟩,⟨EFLM36Tree.T027.g228,[9,7,6,8,3,4,0,5,1,2,10,11,12]⟩,⟨EFLM36Tree.T033.g274,[9,7,0,8,2,3,4,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T033.g272,[9,7,0,8,1,2,3,4,5,6,10,11,12]⟩,⟨EFLM36Tree.T027.g230,[9,7,6,8,3,4,2,5,1,0,10,11,12]⟩,⟨EFLM36Tree.T033.g277,[9,7,0,8,2,3,5,4,6,1,10,11,12]⟩,⟨EFLM36Tree.T027.g229,[9,6,7,8,1,2,3,4,0,5,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [18,17,11,11,10,10,8,8,0,0,0] [3,3,0,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N009

namespace EFLM36Bulk.D009N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T023.g198,[9,6,7,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T023.g191,[9,6,7,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T022.g184,[9,6,7,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T025.g212,[9,7,0,8,3,4,1,6,5,2,10,11,12]⟩,⟨EFLM36Tree.T027.g223,[9,7,0,8,2,3,4,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T026.g217,[9,7,0,8,5,4,1,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T027.g226,[9,7,0,8,5,3,4,6,2,1,10,11,12]⟩,⟨EFLM36Tree.T026.g222,[9,7,1,8,6,2,3,4,0,5,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false]] 11 [19,16,10,10,10,10,9,9,0,0,0] [2,4,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N010

namespace EFLM36Bulk.D009N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T023.g191,[9,7,6,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T022.g183,[9,6,7,8,1,3,4,5,0,2,10,11,12]⟩,⟨EFLM36Tree.T026.g216,[9,7,0,8,3,4,1,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T027.g225,[9,7,0,8,2,3,4,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T023.g195,[9,7,0,8,3,4,5,1,2,6,10,11,12]⟩,⟨EFLM36Tree.T024.g200,[9,7,0,8,2,3,4,5,1,6,10,11,12]⟩,⟨EFLM36Tree.T025.g213,[9,7,0,8,2,3,4,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T026.g221,[9,7,0,8,3,5,4,6,2,1,10,11,12]⟩,⟨EFLM36Tree.T027.g224,[9,7,1,8,2,6,3,4,0,5,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false,false]] 11 [19,16,11,10,10,10,9,8,0,0,0] [2,4,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N011

namespace EFLM36Bulk.D009N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T022.g184,[9,7,6,8,2,3,4,5,0,1,10,11,12]⟩,⟨EFLM36Tree.T026.g220,[9,7,0,8,2,3,4,6,5,1,10,11,12]⟩,⟨EFLM36Tree.T023.g196,[9,7,0,8,2,3,4,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T026.g219,[9,7,0,8,2,3,5,4,1,6,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,16,11,11,10,10,8,8,0,0,0] [2,4,0,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N012

namespace EFLM36Bulk.D009N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [19,17,10,10,10,10,9,8,0,0,0] [2,3,1,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,true,false,false,false,false,true,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N014.done,EFLM36Bulk.D009N015.done,EFLM36Bulk.D009N016.done,EFLM36Bulk.D009N017.done,EFLM36Bulk.D009N018.done,EFLM36Bulk.D009N019.done,EFLM36Bulk.D009N020.done,True.intro⟩
end EFLM36Bulk.D009N013

namespace EFLM36Bulk.D009N021
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T026.g217,[9,0,7,8,5,4,1,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T027.g226,[9,0,7,8,5,3,4,6,2,1,10,11,12]⟩,⟨EFLM36Tree.T026.g222,[9,1,7,8,6,2,3,4,0,5,10,11,12]⟩,⟨EFLM36Tree.T026.g221,[9,0,7,8,5,3,4,6,2,1,10,11,12]⟩,⟨EFLM36Tree.T027.g224,[9,1,7,8,6,2,3,4,0,5,10,11,12]⟩,⟨EFLM36Tree.T026.g219,[9,0,7,8,5,2,3,4,1,6,10,11,12]⟩,⟨EFLM36Tree.T041.g336,[9,0,7,8,4,5,2,6,3,1,10,11,12]⟩,⟨EFLM36Tree.T041.g336,[9,0,7,8,4,2,6,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T029.g239,[9,6,1,8,2,4,5,3,7,0,10,11,12]⟩,⟨EFLM36Tree.T029.g239,[9,6,1,8,2,4,3,5,7,0,10,11,12]⟩,⟨EFLM36Tree.T028.g236,[9,6,1,8,2,4,0,5,7,3,10,11,12]⟩,⟨EFLM36Tree.T033.g278,[9,0,6,8,5,4,2,3,1,7,10,11,12]⟩,⟨EFLM36Tree.T034.g281,[9,0,6,8,5,3,4,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T041.g337,[9,7,0,8,3,4,5,6,1,2,10,11,12]⟩,⟨EFLM36Tree.T041.g335,[9,7,0,8,3,4,2,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T033.g276,[9,6,0,8,1,5,4,3,2,7,10,11,12]⟩]
theorem done : Node [[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,11,10,10,10,8,8,0,0,0] [2,3,0,1,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N021

namespace EFLM36Bulk.D009N023
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T024.g202,[9,6,8,7,3,4,5,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T024.g201,[9,8,6,7,2,4,5,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T024.g201,[9,8,7,6,4,5,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T024.g202,[9,6,7,8,3,4,5,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T028.g231,[9,8,6,7,4,0,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T028.g234,[9,8,6,7,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T028.g231,[9,8,7,6,4,0,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T028.g233,[9,8,6,7,2,4,5,1,3,0,10,11,12]⟩,⟨EFLM36Tree.T028.g232,[9,8,6,7,2,3,4,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T028.g234,[9,8,7,6,3,4,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T028.g232,[9,8,7,6,3,4,2,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [18,18,10,10,10,9,9,9,0,0,0] [3,3,1,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N023

namespace EFLM36Bulk.D009N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T024.g201,[9,6,8,7,2,4,5,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T024.g203,[9,6,7,8,2,4,5,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T024.g201,[9,6,7,8,2,4,5,0,1,3,10,11,12]⟩,⟨EFLM36Tree.T029.g240,[9,8,6,7,4,0,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T029.g242,[9,8,6,7,4,3,5,2,0,1,10,11,12]⟩,⟨EFLM36Tree.T031.g255,[9,8,7,6,4,2,5,3,1,0,10,11,12]⟩,⟨EFLM36Tree.T030.g253,[9,8,7,6,4,1,2,3,5,0,10,11,12]⟩,⟨EFLM36Tree.T031.g256,[9,8,6,7,4,3,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T029.g242,[9,8,7,6,4,3,5,2,0,1,10,11,12]⟩,⟨EFLM36Tree.T031.g256,[9,8,7,6,4,3,5,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T029.g241,[9,8,6,7,4,2,3,0,5,1,10,11,12]⟩,⟨EFLM36Tree.T030.g254,[9,8,7,6,4,3,2,1,5,0,10,11,12]⟩,⟨EFLM36Tree.T031.g255,[9,8,6,7,4,2,5,1,3,0,10,11,12]⟩,⟨EFLM36Tree.T030.g254,[9,8,6,7,4,2,3,1,5,0,10,11,12]⟩,⟨EFLM36Tree.T030.g253,[9,8,6,7,4,1,2,3,5,0,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [18,18,11,10,10,9,9,8,0,0,0] [3,3,0,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N024

namespace EFLM36Bulk.D009N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T024.g201,[9,7,8,6,4,5,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T024.g201,[9,7,6,8,4,5,2,3,0,1,10,11,12]⟩,⟨EFLM36Tree.T030.g250,[9,8,6,7,3,4,5,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T032.g264,[9,8,7,6,3,4,5,2,1,0,10,11,12]⟩,⟨EFLM36Tree.T032.g263,[9,8,7,6,3,4,2,5,1,0,10,11,12]⟩,⟨EFLM36Tree.T030.g252,[9,8,7,6,3,4,2,1,0,5,10,11,12]⟩,⟨EFLM36Tree.T032.g264,[9,8,6,7,3,4,5,2,1,0,10,11,12]⟩,⟨EFLM36Tree.T034.g286,[9,8,7,0,3,4,5,2,1,6,10,11,12]⟩,⟨EFLM36Tree.T032.g263,[9,8,6,7,3,4,2,5,1,0,10,11,12]⟩,⟨EFLM36Tree.T034.g286,[9,8,0,7,3,4,5,2,6,1,10,11,12]⟩,⟨EFLM36Tree.T030.g252,[9,8,6,7,3,4,2,1,0,5,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false]] 11 [18,18,11,11,10,9,8,8,0,0,0] [3,3,0,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N025

namespace EFLM36Bulk.D009N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T024.g202,[9,7,6,8,3,4,5,0,1,2,10,11,12]⟩,⟨EFLM36Tree.T034.g285,[9,8,7,0,2,3,4,5,1,6,10,11,12]⟩]
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,18,11,11,11,8,8,8,0,0,0] [3,3,0,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D009N026

namespace EFLM36Bulk.D009N027
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [19,18,10,10,10,9,9,8,0,0,0] [2,3,1,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,true,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,true,false,false,false,false,true,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,false,true,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N028.done,EFLM36Bulk.D009N029.done,EFLM36Bulk.D009N030.done,EFLM36Bulk.D009N031.done,EFLM36Bulk.D009N032.done,EFLM36Bulk.D009N033.done,EFLM36Bulk.D009N034.done,EFLM36Bulk.D009N035.done,True.intro⟩
end EFLM36Bulk.D009N027
