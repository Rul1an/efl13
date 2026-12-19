module
public import EFL13.M36Bulk.H10B009
public import EFL13.M36Bulk.H10B010
public import EFL13.M36Bulk.H10B011
public import EFL13.M36Bulk.H10B012
public import EFL13.M36Bulk.H10B013
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T060
public import EFL13.M36Tree.T061
public import EFL13.M36Tree.T069
public import EFL13.M36Tree.T070
public import EFL13.M36Tree.T071
public import EFL13.M36Tree.T072
public import EFL13.M36Tree.T074
public import EFL13.M36Tree.T075
public import EFL13.M36Tree.T085
public import EFL13.M36Tree.T086
@[expose] public section

namespace EFLM36Bulk.D002N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g496,[9,7,10,8,0,3,4,5,1,2,6,11,12]⟩,⟨EFLM36Tree.T061.g499,[8,7,10,9,0,5,3,4,2,1,6,11,12]⟩,⟨EFLM36Tree.T061.g500,[9,10,7,8,6,1,2,3,4,5,0,11,12]⟩,⟨EFLM36Tree.T069.g566,[9,7,10,8,2,4,0,6,3,1,5,11,12]⟩,⟨EFLM36Tree.T071.g580,[9,8,10,7,4,1,2,6,5,0,3,11,12]⟩,⟨EFLM36Tree.T070.g569,[9,8,10,7,4,2,3,0,5,1,6,11,12]⟩,⟨EFLM36Tree.T072.g585,[9,8,10,7,4,1,2,3,5,0,6,11,12]⟩,⟨EFLM36Tree.T071.g577,[9,7,10,8,1,4,5,6,2,3,0,11,12]⟩,⟨EFLM36Tree.T070.g571,[9,7,10,8,3,5,0,6,1,2,4,11,12]⟩,⟨EFLM36Tree.T072.g588,[9,8,10,7,4,5,2,6,1,0,3,11,12]⟩,⟨EFLM36Tree.T070.g572,[9,7,10,8,3,5,4,0,1,2,6,11,12]⟩,⟨EFLM36Tree.T070.g574,[9,8,10,7,4,5,1,2,0,6,3,11,12]⟩,⟨EFLM36Tree.T072.g590,[9,8,10,7,4,5,2,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T072.g588,[9,7,10,8,2,5,4,6,3,1,0,11,12]⟩,⟨EFLM36Tree.T074.g606,[9,8,10,7,3,5,1,2,4,6,0,11,12]⟩,⟨EFLM36Tree.T072.g591,[9,7,10,8,3,4,5,6,1,2,0,11,12]⟩,⟨EFLM36Tree.T074.g607,[9,7,10,8,2,4,5,3,1,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,false,true,false,false,false,true,true,false,false,false]] 11 [17,16,11,10,10,10,9,9,8,0,0] [3,4,0,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N007

namespace EFLM36Bulk.D002N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g497,[9,7,10,8,0,1,3,4,2,5,6,11,12]⟩,⟨EFLM36Tree.T061.g500,[9,7,10,8,1,2,6,3,0,4,5,11,12]⟩,⟨EFLM36Tree.T069.g568,[9,7,10,8,2,3,0,6,1,4,5,11,12]⟩,⟨EFLM36Tree.T071.g577,[9,8,10,7,4,5,1,6,0,2,3,11,12]⟩,⟨EFLM36Tree.T070.g569,[9,7,10,8,2,3,4,0,1,5,6,11,12]⟩,⟨EFLM36Tree.T071.g581,[9,8,10,7,4,5,1,2,0,3,6,11,12]⟩,⟨EFLM36Tree.T069.g563,[9,7,10,8,2,3,4,5,1,0,6,11,12]⟩,⟨EFLM36Tree.T071.g580,[9,7,10,8,1,2,4,6,3,5,0,11,12]⟩,⟨EFLM36Tree.T071.g581,[9,7,10,8,1,2,4,5,3,6,0,11,12]⟩,⟨EFLM36Tree.T072.g589,[9,7,10,8,2,3,5,6,1,4,0,11,12]⟩,⟨EFLM36Tree.T074.g606,[9,7,10,8,1,2,5,3,0,4,6,11,12]⟩,⟨EFLM36Tree.T072.g590,[9,7,10,8,2,3,5,4,1,6,0,11,12]⟩,⟨EFLM36Tree.T070.g574,[9,7,10,8,1,2,5,4,3,0,6,11,12]⟩,⟨EFLM36Tree.T072.g586,[9,7,10,8,2,3,4,5,1,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,false,true,true,false,false,true,false,false,false,false]] 11 [17,16,11,11,10,10,9,8,8,0,0] [3,4,0,0,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N008

namespace EFLM36Bulk.D002N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g498,[9,7,10,8,0,1,2,3,4,5,6,11,12]⟩,⟨EFLM36Tree.T071.g584,[9,7,10,8,1,2,3,6,4,5,0,11,12]⟩,⟨EFLM36Tree.T072.g585,[9,7,10,8,1,2,3,4,5,6,0,11,12]⟩,⟨EFLM36Tree.T070.g575,[9,7,10,8,1,2,3,5,4,0,6,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false]] 11 [17,16,11,11,11,10,8,8,8,0,0] [3,4,0,0,0,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N009

namespace EFLM36Bulk.D002N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false]] 11 [17,17,10,10,10,10,9,9,8,0,0] [3,3,1,1,1,1,1,1,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,true,false,false,false,true,false,true,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,false,true,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,false,true,false,false],[true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,true,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N011.done,EFLM36Bulk.D002N012.done,EFLM36Bulk.D002N013.done,EFLM36Bulk.D002N014.done,EFLM36Bulk.D002N015.done,EFLM36Bulk.D002N016.done,EFLM36Bulk.D002N017.done,EFLM36Bulk.D002N018.done,EFLM36Bulk.D002N019.done,EFLM36Bulk.D002N020.done,EFLM36Bulk.D002N021.done,True.intro⟩
end EFLM36Bulk.D002N010

namespace EFLM36Bulk.D002N022
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false,false]] 11 [17,17,11,10,10,10,9,8,8,0,0] [3,3,0,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,true,false,false,false,true,true,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,false,true,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N023.done,EFLM36Bulk.D002N024.done,EFLM36Bulk.D002N025.done,EFLM36Bulk.D002N026.done,EFLM36Bulk.D002N027.done,EFLM36Bulk.D002N028.done,EFLM36Bulk.D002N029.done,EFLM36Bulk.D002N030.done,EFLM36Bulk.D002N031.done,EFLM36Bulk.D002N032.done,EFLM36Bulk.D002N033.done,True.intro⟩
end EFLM36Bulk.D002N022

namespace EFLM36Bulk.D002N034
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T070.g573,[9,10,7,8,4,5,0,6,1,2,3,11,12]⟩,⟨EFLM36Tree.T072.g591,[9,10,8,7,4,5,3,6,1,2,0,11,12]⟩,⟨EFLM36Tree.T072.g586,[9,10,8,7,4,5,2,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T072.g591,[9,10,7,8,4,5,3,6,1,2,0,11,12]⟩,⟨EFLM36Tree.T074.g607,[9,10,7,8,4,5,2,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T072.g586,[9,10,7,8,4,5,2,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T085.g696,[9,7,8,10,2,3,1,5,4,0,6,11,12]⟩,⟨EFLM36Tree.T085.g696,[9,7,8,10,2,3,5,1,4,0,6,11,12]⟩,⟨EFLM36Tree.T085.g695,[9,7,8,10,2,3,1,6,4,0,5,11,12]⟩,⟨EFLM36Tree.T075.g615,[9,6,8,10,0,1,2,3,4,5,7,11,12]⟩,⟨EFLM36Tree.T085.g694,[9,7,10,8,2,3,4,5,1,6,0,11,12]⟩,⟨EFLM36Tree.T086.g697,[9,7,10,8,2,3,4,1,6,5,0,11,12]⟩,⟨EFLM36Tree.T075.g614,[9,6,10,8,0,1,4,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T075.g613,[9,6,10,8,0,1,4,5,2,3,7,11,12]⟩,⟨EFLM36Tree.T086.g697,[9,7,8,10,2,3,4,1,0,6,5,11,12]⟩,⟨EFLM36Tree.T085.g694,[9,7,8,10,2,3,4,5,0,1,6,11,12]⟩,⟨EFLM36Tree.T075.g614,[9,6,8,10,0,1,4,2,5,3,7,11,12]⟩,⟨EFLM36Tree.T075.g616,[9,6,8,10,0,1,4,5,2,3,7,11,12]⟩,⟨EFLM36Tree.T075.g613,[9,6,8,10,0,1,4,5,2,3,7,11,12]⟩]
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [17,17,11,11,10,10,8,8,8,0,0] [3,3,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N034

namespace EFLM36Bulk.D002N036
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g498,[7,10,8,9,0,1,2,4,5,6,3,11,12]⟩,⟨EFLM36Tree.T061.g500,[7,10,8,9,0,1,2,4,5,6,3,11,12]⟩,⟨EFLM36Tree.T061.g500,[7,10,9,8,1,2,0,6,4,5,3,11,12]⟩,⟨EFLM36Tree.T061.g498,[7,10,9,8,0,1,2,4,5,6,3,11,12]⟩,⟨EFLM36Tree.T069.g561,[10,8,9,7,3,0,6,4,5,1,2,11,12]⟩,⟨EFLM36Tree.T070.g576,[10,8,9,7,2,3,6,4,5,0,1,11,12]⟩,⟨EFLM36Tree.T069.g564,[9,7,10,8,4,5,0,2,3,1,6,11,12]⟩,⟨EFLM36Tree.T071.g582,[9,8,10,7,1,2,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T071.g582,[8,9,7,10,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T069.g561,[10,8,7,9,3,0,6,1,4,5,2,11,12]⟩,⟨EFLM36Tree.T072.g587,[8,10,7,9,1,4,0,3,5,6,2,11,12]⟩,⟨EFLM36Tree.T070.g570,[9,7,10,8,5,4,0,3,1,2,6,11,12]⟩,⟨EFLM36Tree.T069.g561,[8,10,7,9,1,4,5,3,0,6,2,11,12]⟩,⟨EFLM36Tree.T070.g570,[7,9,10,8,3,1,2,5,4,0,6,11,12]⟩,⟨EFLM36Tree.T070.g570,[9,7,8,10,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T069.g564,[7,9,8,10,1,2,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T070.g576,[10,8,7,9,2,3,6,4,5,0,1,11,12]⟩,⟨EFLM36Tree.T071.g582,[8,9,10,7,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T069.g561,[8,10,9,7,4,5,1,3,0,6,2,11,12]⟩,⟨EFLM36Tree.T069.g564,[7,9,10,8,2,3,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g564,[9,7,8,10,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T070.g570,[7,9,8,10,1,2,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T071.g582,[9,8,7,10,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[false,false,false,false,false,true,true,true,false,false,false]] 11 [16,16,10,10,10,9,9,9,8,0,0] [4,4,1,1,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N036

namespace EFLM36Bulk.D002N037
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T061.g497,[7,10,8,9,2,0,1,5,6,3,4,11,12]⟩,⟨EFLM36Tree.T061.g499,[7,10,8,9,2,0,1,5,6,3,4,11,12]⟩,⟨EFLM36Tree.T061.g497,[7,10,9,8,2,0,1,5,6,3,4,11,12]⟩,⟨EFLM36Tree.T069.g562,[10,8,7,9,5,0,6,1,4,2,3,11,12]⟩,⟨EFLM36Tree.T071.g579,[10,8,9,7,5,3,6,4,0,1,2,11,12]⟩,⟨EFLM36Tree.T069.g565,[9,7,10,8,2,4,0,3,1,5,6,11,12]⟩,⟨EFLM36Tree.T071.g578,[9,8,10,7,4,1,2,5,0,3,6,11,12]⟩,⟨EFLM36Tree.T069.g561,[9,7,10,8,2,4,5,3,1,0,6,11,12]⟩,⟨EFLM36Tree.T071.g578,[8,9,7,10,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T070.g576,[7,9,8,10,1,2,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T071.g579,[10,8,7,9,5,3,6,4,0,1,2,11,12]⟩,⟨EFLM36Tree.T071.g578,[8,9,10,7,4,5,0,1,2,3,6,11,12]⟩,⟨EFLM36Tree.T069.g562,[8,10,7,9,5,1,4,0,6,2,3,11,12]⟩,⟨EFLM36Tree.T069.g565,[7,9,10,8,2,3,1,4,0,5,6,11,12]⟩,⟨EFLM36Tree.T069.g561,[7,9,10,8,2,3,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g565,[9,7,8,10,2,4,0,1,3,5,6,11,12]⟩,⟨EFLM36Tree.T069.g565,[7,9,8,10,2,1,3,4,0,5,6,11,12]⟩,⟨EFLM36Tree.T072.g587,[7,9,8,10,2,1,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g561,[7,9,8,10,2,1,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T071.g578,[9,8,7,10,4,1,2,5,0,3,6,11,12]⟩,⟨EFLM36Tree.T070.g576,[7,9,10,8,1,2,3,4,5,6,0,11,12]⟩,⟨EFLM36Tree.T069.g561,[9,7,8,10,2,4,5,1,3,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[false,false,true,false,false,true,true,false,false,false,false]] 11 [16,16,11,10,10,9,9,8,8,0,0] [4,4,0,1,1,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N037

namespace EFLM36Bulk.D002N038
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g496,[7,10,8,9,1,2,0,6,3,4,5,11,12]⟩,⟨EFLM36Tree.T060.g496,[7,10,9,8,1,2,0,6,3,4,5,11,12]⟩,⟨EFLM36Tree.T071.g583,[8,10,7,9,4,5,0,6,1,2,3,11,12]⟩,⟨EFLM36Tree.T069.g567,[9,7,10,8,2,3,0,1,4,5,6,11,12]⟩,⟨EFLM36Tree.T069.g567,[7,9,10,8,2,3,1,0,4,5,6,11,12]⟩,⟨EFLM36Tree.T069.g562,[7,9,10,8,2,3,1,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g567,[9,7,8,10,2,3,0,1,4,5,6,11,12]⟩,⟨EFLM36Tree.T071.g579,[7,9,8,10,1,2,3,4,5,0,6,11,12]⟩,⟨EFLM36Tree.T069.g567,[7,9,8,10,2,3,1,0,4,5,6,11,12]⟩,⟨EFLM36Tree.T071.g579,[7,9,10,8,1,2,3,4,5,6,0,11,12]⟩,⟨EFLM36Tree.T069.g562,[7,9,8,10,2,3,1,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false]] 11 [16,16,11,11,10,9,8,8,8,0,0] [4,4,0,0,1,1,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N038

namespace EFLM36Bulk.D002N039
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T060.g495,[7,10,8,9,0,1,2,3,4,5,6,11,12]⟩,⟨EFLM36Tree.T071.g583,[7,9,8,10,1,2,3,4,5,0,6,11,12]⟩]
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [16,16,11,11,11,8,8,8,8,0,0] [4,4,0,0,0,2,2,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N039

namespace EFLM36Bulk.D002N040
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false]] 11 [17,16,10,10,10,9,9,8,8,0,0] [3,4,1,1,1,1,1,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,true,true,false,false],[false,false,false,false,true,true,true,false,false,false],[false,true,false,false,false,false,true,true,false,false],[false,true,false,false,true,false,true,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false],[true,false,false,false,true,false,true,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,true,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N041.done,EFLM36Bulk.D002N042.done,EFLM36Bulk.D002N043.done,EFLM36Bulk.D002N044.done,EFLM36Bulk.D002N045.done,EFLM36Bulk.D002N046.done,EFLM36Bulk.D002N047.done,EFLM36Bulk.D002N048.done,EFLM36Bulk.D002N049.done,EFLM36Bulk.D002N050.done,EFLM36Bulk.D002N051.done,EFLM36Bulk.D002N052.done,EFLM36Bulk.D002N053.done,EFLM36Bulk.D002N054.done,True.intro⟩
end EFLM36Bulk.D002N040

namespace EFLM36Bulk.D002N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false]] 11 [17,16,11,10,10,9,8,8,8,0,0] [3,4,0,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N056.done,EFLM36Bulk.D002N057.done,EFLM36Bulk.D002N058.done,EFLM36Bulk.D002N059.done,EFLM36Bulk.D002N060.done,EFLM36Bulk.D002N061.done,EFLM36Bulk.D002N062.done,EFLM36Bulk.D002N063.done,EFLM36Bulk.D002N064.done,EFLM36Bulk.D002N065.done,EFLM36Bulk.D002N066.done,True.intro⟩
end EFLM36Bulk.D002N055
