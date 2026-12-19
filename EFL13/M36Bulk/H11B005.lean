module
public import EFL13.M36Bulk.H10B020
public import EFL13.M36Bulk.H10B021
public import EFL13.M36Bulk.H10B022
public import EFL13.M36Bulk.H10B023
public import EFL13.M36Bulk.H10B024
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N223
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,17,10,10,9,8,8,8,8,0,0] [2,3,1,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N224.done,EFLM36Bulk.D002N238.done,EFLM36Bulk.D002N239.done,EFLM36Bulk.D002N240.done,EFLM36Bulk.D002N241.done,EFLM36Bulk.D002N242.done,EFLM36Bulk.D002N256.done,EFLM36Bulk.D002N257.done,True.intro⟩
end EFLM36Bulk.D002N223

namespace EFLM36Bulk.D002N258
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,11,10,8,8,8,8,8,0,0] [2,3,0,1,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N259.done,EFLM36Bulk.D002N260.done,EFLM36Bulk.D002N261.done,EFLM36Bulk.D002N262.done,True.intro⟩
end EFLM36Bulk.D002N258

namespace EFLM36Bulk.D002N264
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,10,9,9,9,8,8,8,0,0] [3,3,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N265.done,EFLM36Bulk.D002N266.done,EFLM36Bulk.D002N267.done,EFLM36Bulk.D002N268.done,EFLM36Bulk.D002N269.done,EFLM36Bulk.D002N270.done,EFLM36Bulk.D002N271.done,EFLM36Bulk.D002N272.done,EFLM36Bulk.D002N281.done,EFLM36Bulk.D002N290.done,EFLM36Bulk.D002N291.done,EFLM36Bulk.D002N292.done,True.intro⟩
end EFLM36Bulk.D002N264

namespace EFLM36Bulk.D002N293
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,18,11,9,9,8,8,8,8,0,0] [3,3,0,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N294.done,EFLM36Bulk.D002N295.done,EFLM36Bulk.D002N296.done,EFLM36Bulk.D002N297.done,EFLM36Bulk.D002N298.done,EFLM36Bulk.D002N299.done,True.intro⟩
end EFLM36Bulk.D002N293

namespace EFLM36Bulk.D002N300
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,10,9,9,8,8,8,8,0,0] [2,3,1,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N301.done,EFLM36Bulk.D002N315.done,EFLM36Bulk.D002N316.done,EFLM36Bulk.D002N317.done,EFLM36Bulk.D002N318.done,EFLM36Bulk.D002N319.done,EFLM36Bulk.D002N328.done,EFLM36Bulk.D002N329.done,True.intro⟩
end EFLM36Bulk.D002N300

namespace EFLM36Bulk.D002N330
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,18,11,9,8,8,8,8,8,0,0] [2,3,0,1,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N331.done,EFLM36Bulk.D002N332.done,EFLM36Bulk.D002N333.done,EFLM36Bulk.D002N334.done,True.intro⟩
end EFLM36Bulk.D002N330

namespace EFLM36Bulk.D002N335
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,19,10,9,8,8,8,8,8,0,0] [2,2,1,1,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N336.done,EFLM36Bulk.D002N345.done,EFLM36Bulk.D002N346.done,EFLM36Bulk.D002N347.done,EFLM36Bulk.D002N348.done,EFLM36Bulk.D002N349.done,EFLM36Bulk.D002N350.done,True.intro⟩
end EFLM36Bulk.D002N335

namespace EFLM36Bulk.D002N351
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g791,[0,10,8,9,5,1,3,4,2,6,7,11,12]⟩,⟨EFLM36Tree.T097.g791,[0,10,8,9,5,1,3,2,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g882,[1,10,8,9,5,4,3,2,6,0,7,11,12]⟩,⟨EFLM36Tree.T097.g792,[0,10,8,9,5,1,2,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g886,[2,10,8,9,6,3,1,5,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g886,[2,10,8,9,6,1,3,5,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g882,[1,10,9,8,5,2,6,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g824,[0,10,8,9,5,4,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g872,[2,10,8,9,6,3,1,5,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g832,[0,10,8,9,5,3,4,1,6,7,2,11,12]⟩,⟨EFLM36Tree.T111.g903,[0,4,10,9,6,5,3,1,8,7,2,11,12]⟩,⟨EFLM36Tree.T111.g900,[0,4,9,10,6,2,3,8,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g899,[0,4,9,10,6,1,5,2,7,8,3,11,12]⟩,⟨EFLM36Tree.T111.g901,[9,10,0,4,3,6,1,5,7,8,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,19,11,8,8,8,8,8,8,0,0] [2,2,0,2,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N351

namespace EFLM36Bulk.D003N002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[false,false,false,true,true,true,false,true,false,false,false]] 11 [16,16,16,11,11,11,10,9,0,0,0] [4,4,4,0,0,0,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N002

namespace EFLM36Bulk.D003N003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[false,false,false,true,true,true,true,false,false,false,false]] 11 [16,16,16,11,11,11,11,8,0,0,0] [4,4,4,0,0,0,0,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N003

namespace EFLM36Bulk.D003N004
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[true,false,false,true,true,false,false,true,false,false,false]] 11 [17,16,16,11,11,10,10,9,0,0,0] [3,4,4,0,0,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N004

namespace EFLM36Bulk.D003N005
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[true,false,false,true,true,true,false,false,false,false,false]] 11 [17,16,16,11,11,11,10,8,0,0,0] [3,4,4,0,0,0,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N005
