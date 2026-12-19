module
public import EFL13.M36Bulk.H09B029
public import EFL13.M36Bulk.H09B030
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T002
@[expose] public section

namespace EFLM36Bulk.D005N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g25,[6,0,2,4,1,5,7,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[6,2,0,4,1,7,5,3,8,9,10,11,12]⟩,⟨EFLM36Tree.T002.g25,[2,6,0,4,7,1,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,36,34,33,16,0,0,0,0,0] [1,3,3,3,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N015

namespace EFLM36Bulk.D005N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g25,[6,2,4,0,1,7,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [39,36,35,32,16,0,0,0,0,0] [1,3,2,4,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N016

namespace EFLM36Bulk.D005N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T002.g25,[2,6,4,0,7,1,5,3,8,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [39,37,34,32,16,0,0,0,0,0] [1,2,3,4,2,0,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D005N017

namespace EFLM36Bulk.D006N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false]] 10 [20,20,20,20,18,17,16,16,16,16] [1,1,1,1,1,1,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,false,false,false],[false,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N004.done,EFLM36Bulk.D006N022.done,EFLM36Bulk.D006N023.done,EFLM36Bulk.D006N024.done,True.intro⟩
end EFLM36Bulk.D006N003

namespace EFLM36Bulk.D006N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[false,false,false,false,true,false,false,false,false,false]] 10 [20,20,20,20,19,16,16,16,16,16] [1,1,1,1,0,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N026.done,EFLM36Bulk.D006N027.done,True.intro⟩
end EFLM36Bulk.D006N025

namespace EFLM36Bulk.D006N028
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,20,18,16,16,16,16,16] [0,1,1,1,1,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N029.done,True.intro⟩
end EFLM36Bulk.D006N028

namespace EFLM36Bulk.D006N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,false,false,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,20,16,16,16,16,16,16] [1,1,1,1,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N035.done,EFLM36Bulk.D006N039.done,True.intro⟩
end EFLM36Bulk.D006N034

namespace EFLM36Bulk.D007N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [20,20,20,20,20,18,18,18,16,0] [1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N005.done,EFLM36Bulk.D007N006.done,EFLM36Bulk.D007N007.done,True.intro⟩
end EFLM36Bulk.D007N004

namespace EFLM36Bulk.D007N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[false,false,false,false,false,false,false,false,false,false]] 10 [22,20,20,20,20,18,18,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N010.done,True.intro⟩
end EFLM36Bulk.D007N009

namespace EFLM36Bulk.D007N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,false,false,false,true,false,false]] 10 [20,20,20,20,18,18,18,17,16,0] [1,1,1,1,1,1,1,1,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,true,false],[false,false,false,false,false,false,true,false,false],[false,false,false,true,false,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N023.done,EFLM36Bulk.D007N028.done,EFLM36Bulk.D007N029.done,EFLM36Bulk.D007N034.done,True.intro⟩
end EFLM36Bulk.D007N022

namespace EFLM36Bulk.D007N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,false,true,false,false,false,false,false]] 10 [20,20,20,20,19,18,18,16,16,0] [1,1,1,1,0,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,false,false],[false,false,false,false,true,false,false,false,false],[true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N036.done,EFLM36Bulk.D007N041.done,EFLM36Bulk.D007N042.done,True.intro⟩
end EFLM36Bulk.D007N035

namespace EFLM36Bulk.D007N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,false,false,false]] 10 [21,20,20,20,18,18,18,16,16,0] [0,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N044.done,True.intro⟩
end EFLM36Bulk.D007N043
