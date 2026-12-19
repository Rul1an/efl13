module
public import EFL13.M36Bulk.H09B013
public import EFL13.M36Bulk.H09B014
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T095
public import EFL13.M36Tree.T096
public import EFL13.M36Tree.T097
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T101
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T103
public import EFL13.M36Tree.T104
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T107
public import EFL13.M36Tree.T108
public import EFL13.M36Tree.T109
public import EFL13.M36Tree.T110
public import EFL13.M36Tree.T111
@[expose] public section

namespace EFLM36Bulk.D002N319
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,20,18,18,17,16,16,16,0,0] [2,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N320.done,EFLM36Bulk.D002N321.done,EFLM36Bulk.D002N322.done,EFLM36Bulk.D002N323.done,EFLM36Bulk.D002N324.done,EFLM36Bulk.D002N325.done,EFLM36Bulk.D002N326.done,EFLM36Bulk.D002N327.done,True.intro⟩
end EFLM36Bulk.D002N319

namespace EFLM36Bulk.D002N328
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[10,8,0,9,4,5,1,2,3,7,6,11,12]⟩,⟨EFLM36Tree.T097.g789,[10,8,0,9,4,5,1,3,2,7,6,11,12]⟩,⟨EFLM36Tree.T108.g878,[10,8,1,9,4,5,3,2,6,0,7,11,12]⟩,⟨EFLM36Tree.T097.g788,[10,8,0,9,2,5,1,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g883,[10,8,1,9,4,5,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[10,8,1,9,6,5,3,2,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g884,[10,8,1,9,6,5,2,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g818,[10,8,0,9,3,5,4,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[10,8,1,9,6,5,3,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T101.g823,[0,8,10,9,5,4,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T108.g873,[10,9,1,8,3,5,6,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g831,[10,8,0,9,4,5,3,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,20,19,18,16,16,16,16,0,0] [2,1,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N328

namespace EFLM36Bulk.D002N329
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g791,[0,8,10,9,5,1,3,4,2,6,7,11,12]⟩,⟨EFLM36Tree.T097.g791,[0,8,10,9,5,1,3,2,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g882,[1,8,10,9,5,4,3,2,6,0,7,11,12]⟩,⟨EFLM36Tree.T097.g792,[0,8,10,9,5,1,2,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g886,[2,8,10,9,6,3,1,5,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g886,[2,8,10,9,6,1,3,5,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g882,[1,9,10,8,5,2,6,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g824,[0,8,10,9,5,4,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g872,[2,8,10,9,6,3,1,5,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g832,[0,8,10,9,5,3,4,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,21,18,18,16,16,16,16,0,0] [2,0,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N329

namespace EFLM36Bulk.D002N331
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g897,[10,0,8,9,4,7,1,2,3,5,6,11,12]⟩,⟨EFLM36Tree.T110.g889,[10,0,8,9,4,7,1,5,3,2,6,11,12]⟩,⟨EFLM36Tree.T110.g893,[10,0,8,9,4,7,3,1,5,2,6,11,12]⟩,⟨EFLM36Tree.T098.g793,[10,8,6,9,4,3,2,1,0,5,7,11,12]⟩,⟨EFLM36Tree.T100.g814,[10,6,8,9,2,1,4,0,5,3,7,11,12]⟩,⟨EFLM36Tree.T100.g816,[10,8,6,9,4,0,2,1,5,3,7,11,12]⟩,⟨EFLM36Tree.T105.g854,[10,0,8,9,5,6,4,1,2,3,7,11,12]⟩,⟨EFLM36Tree.T104.g845,[10,8,7,9,4,1,2,3,5,6,0,11,12]⟩,⟨EFLM36Tree.T095.g770,[10,6,8,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,6,8,9,2,1,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g782,[10,6,8,9,2,1,0,3,5,4,7,11,12]⟩,⟨EFLM36Tree.T096.g780,[10,6,8,9,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T104.g844,[10,7,8,9,3,2,4,1,5,6,0,11,12]⟩,⟨EFLM36Tree.T103.g835,[10,8,7,9,4,3,1,2,0,5,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,22,18,17,17,16,16,16,0,0] [3,0,1,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N331

namespace EFLM36Bulk.D002N332
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T095.g772,[10,6,8,9,2,1,3,4,0,5,7,11,12]⟩,⟨EFLM36Tree.T095.g772,[10,6,8,9,2,1,3,0,5,4,7,11,12]⟩,⟨EFLM36Tree.T097.g785,[10,6,8,9,2,1,0,5,3,4,7,11,12]⟩,⟨EFLM36Tree.T103.g840,[10,8,7,9,4,2,3,5,1,0,6,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,22,19,17,16,16,16,16,0,0] [3,0,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N332

namespace EFLM36Bulk.D002N333
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[0,8,10,9,5,1,4,3,2,6,7,11,12]⟩,⟨EFLM36Tree.T097.g789,[0,8,10,9,5,1,4,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T108.g878,[1,8,10,9,5,3,4,2,6,7,0,11,12]⟩,⟨EFLM36Tree.T097.g788,[0,8,10,9,5,1,2,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[1,8,10,9,5,3,6,2,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g883,[1,8,10,9,5,2,4,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T109.g884,[1,8,10,9,5,2,6,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g823,[10,8,0,9,4,2,5,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T108.g873,[10,8,1,9,3,2,5,6,0,4,7,11,12]⟩,⟨EFLM36Tree.T101.g818,[0,8,10,9,5,4,3,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[1,8,10,9,5,3,6,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g831,[10,9,0,8,4,3,5,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,22,18,17,16,16,16,16,0,0] [2,0,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N333

namespace EFLM36Bulk.D002N334
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g819,[10,8,0,9,4,5,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g870,[10,8,1,9,3,5,2,6,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,22,19,16,16,16,16,16,0,0] [2,0,0,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N334

namespace EFLM36Bulk.D002N336
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,20,18,17,17,16,16,16,0,0] [2,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N337.done,EFLM36Bulk.D002N338.done,EFLM36Bulk.D002N339.done,EFLM36Bulk.D002N340.done,EFLM36Bulk.D002N341.done,EFLM36Bulk.D002N342.done,EFLM36Bulk.D002N343.done,EFLM36Bulk.D002N344.done,True.intro⟩
end EFLM36Bulk.D002N336

namespace EFLM36Bulk.D002N345
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[10,0,8,9,4,5,1,2,3,7,6,11,12]⟩,⟨EFLM36Tree.T097.g789,[10,0,8,9,4,5,1,3,2,7,6,11,12]⟩,⟨EFLM36Tree.T108.g878,[10,1,8,9,4,5,3,2,6,0,7,11,12]⟩,⟨EFLM36Tree.T097.g788,[10,0,8,9,2,5,1,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g883,[10,1,8,9,4,5,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[10,1,8,9,6,5,3,2,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g884,[10,1,8,9,6,5,2,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g818,[10,0,8,9,3,5,4,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[10,1,8,9,6,5,3,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T101.g823,[0,10,8,9,5,4,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T108.g873,[10,1,9,8,3,5,6,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g831,[10,0,8,9,4,5,3,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,20,19,17,16,16,16,16,0,0] [2,1,0,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N345

namespace EFLM36Bulk.D002N346
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T097.g789,[0,10,8,9,5,4,1,2,3,7,6,11,12]⟩,⟨EFLM36Tree.T097.g789,[0,10,8,9,5,4,1,3,2,7,6,11,12]⟩,⟨EFLM36Tree.T108.g878,[1,10,8,9,5,4,3,2,6,0,7,11,12]⟩,⟨EFLM36Tree.T097.g788,[0,10,8,9,5,2,1,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T109.g883,[1,10,8,9,5,4,2,6,3,0,7,11,12]⟩,⟨EFLM36Tree.T108.g879,[1,10,8,9,5,6,3,2,4,7,0,11,12]⟩,⟨EFLM36Tree.T109.g884,[1,10,8,9,5,6,2,4,3,0,7,11,12]⟩,⟨EFLM36Tree.T101.g818,[0,10,8,9,5,3,4,2,7,6,1,11,12]⟩,⟨EFLM36Tree.T107.g871,[1,10,8,9,5,6,3,2,0,4,7,11,12]⟩,⟨EFLM36Tree.T101.g823,[10,0,8,9,4,5,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T108.g873,[10,1,8,9,3,5,2,6,0,4,7,11,12]⟩,⟨EFLM36Tree.T102.g831,[10,0,9,8,4,5,3,1,6,7,2,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,21,18,17,16,16,16,16,0,0] [2,0,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N346

namespace EFLM36Bulk.D002N347
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T101.g819,[10,0,8,9,4,5,2,3,6,7,1,11,12]⟩,⟨EFLM36Tree.T107.g870,[10,1,8,9,3,5,2,6,0,4,7,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,21,19,16,16,16,16,16,0,0] [2,0,0,2,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N347

namespace EFLM36Bulk.D002N348
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T111.g904,[9,10,0,4,3,5,6,7,8,1,2,11,12]⟩,⟨EFLM36Tree.T111.g904,[9,0,10,4,3,6,5,7,8,2,1,11,12]⟩,⟨EFLM36Tree.T111.g904,[0,9,10,4,6,3,5,7,2,8,1,11,12]⟩,⟨EFLM36Tree.T111.g904,[9,0,4,10,3,6,7,5,8,2,1,11,12]⟩,⟨EFLM36Tree.T111.g904,[0,9,4,10,6,3,7,5,2,8,1,11,12]⟩,⟨EFLM36Tree.T107.g866,[9,10,5,0,3,4,1,6,7,8,2,11,12]⟩,⟨EFLM36Tree.T111.g904,[0,4,9,10,6,7,3,5,2,8,1,11,12]⟩,⟨EFLM36Tree.T107.g866,[9,5,10,0,3,1,4,6,7,8,2,11,12]⟩,⟨EFLM36Tree.T107.g866,[9,5,0,10,3,1,6,4,7,8,2,11,12]⟩,⟨EFLM36Tree.T107.g866,[5,9,10,0,1,3,4,6,7,8,2,11,12]⟩,⟨EFLM36Tree.T111.g902,[7,9,2,10,1,3,8,5,0,4,6,11,12]⟩,⟨EFLM36Tree.T107.g866,[5,9,0,10,1,3,6,4,7,8,2,11,12]⟩,⟨EFLM36Tree.T111.g902,[7,9,10,2,1,3,5,8,0,4,6,11,12]⟩,⟨EFLM36Tree.T107.g866,[5,0,9,10,1,6,3,4,7,8,2,11,12]⟩,⟨EFLM36Tree.T111.g902,[7,10,9,2,1,5,3,8,0,4,6,11,12]⟩,⟨EFLM36Tree.T111.g903,[10,9,0,4,5,3,6,1,8,7,2,11,12]⟩,⟨EFLM36Tree.T111.g900,[9,10,0,4,2,3,6,8,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g899,[9,10,0,4,1,5,6,2,7,8,3,11,12]⟩,⟨EFLM36Tree.T111.g903,[10,0,9,4,5,6,3,1,8,7,2,11,12]⟩,⟨EFLM36Tree.T111.g900,[9,0,10,4,2,6,3,8,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g899,[9,0,10,4,1,6,5,2,7,8,3,11,12]⟩,⟨EFLM36Tree.T111.g903,[0,10,9,4,6,5,3,1,8,7,2,11,12]⟩,⟨EFLM36Tree.T111.g900,[0,9,10,4,6,2,3,8,1,5,7,11,12]⟩,⟨EFLM36Tree.T111.g899,[0,9,10,4,6,1,5,2,7,8,3,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [39,20,18,17,16,16,16,16,0,0] [1,1,1,1,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N348
