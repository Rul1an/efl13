module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
@[expose] public section

namespace EFLM36Bulk.D004N057
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[7,4,0,2,8,6,3,1,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[7,0,4,2,8,6,3,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[7,5,0,1,8,6,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [36,35,32,20,18,17,0,0,0,0] [3,2,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N057

namespace EFLM36Bulk.D004N058
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[7,0,3,1,8,6,2,5,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [36,35,32,20,19,16,0,0,0,0] [3,2,4,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N058

namespace EFLM36Bulk.D004N059
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g130,[7,5,0,1,8,6,3,2,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [36,35,32,21,18,16,0,0,0,0] [3,2,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N059

namespace EFLM36Bulk.D004N060
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g113,[0,4,8,7,6,2,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[5,0,8,7,6,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[1,6,8,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[1,6,8,7,0,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[5,0,8,7,6,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[0,5,8,7,1,6,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[0,6,8,7,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[2,6,8,7,1,0,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[2,6,8,7,1,0,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[0,6,8,7,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[7,5,2,1,8,6,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[2,6,8,7,0,4,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[2,6,8,7,3,0,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[1,6,8,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[7,0,3,2,8,6,4,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[1,6,8,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[1,6,8,7,3,0,4,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [36,35,33,20,18,16,0,0,0,0] [3,2,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N060

namespace EFLM36Bulk.D004N061
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[4,7,0,8,2,6,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[5,7,0,8,1,6,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[0,7,4,8,2,6,5,3,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [37,34,32,20,18,17,0,0,0,0] [2,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N061

namespace EFLM36Bulk.D004N062
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g130,[5,7,0,8,1,6,2,3,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,34,32,20,19,16,0,0,0,0] [2,3,4,1,0,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N062

namespace EFLM36Bulk.D004N063
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[0,7,3,8,1,6,5,2,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,34,32,21,18,16,0,0,0,0] [2,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N063

namespace EFLM36Bulk.D004N064
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g146,[6,1,8,0,7,5,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g113,[4,0,8,6,7,2,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[0,5,8,6,7,1,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[0,5,8,6,7,1,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[6,1,8,0,7,5,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[6,2,8,1,7,0,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[6,1,8,2,7,0,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[6,1,8,2,7,0,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[6,0,8,1,7,5,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[6,2,8,1,7,0,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[6,0,8,1,7,5,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[5,0,8,1,7,6,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[5,7,2,8,1,6,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[6,2,8,3,7,0,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[6,2,8,0,7,4,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[6,1,8,3,7,0,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[0,7,3,8,2,6,5,4,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,34,33,20,18,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N064

namespace EFLM36Bulk.D004N065
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g113,[4,6,8,0,2,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[0,6,8,5,1,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[6,0,8,1,5,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[0,6,8,5,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[6,0,8,1,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[0,5,8,6,1,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[5,0,8,1,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[0,7,4,8,1,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[7,0,4,1,8,6,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,35,32,20,18,16,0,0,0,0] [2,2,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N065

namespace EFLM36Bulk.D004N068
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g114,[2,8,6,7,4,0,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[2,8,6,7,0,4,5,3,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[1,8,6,7,5,0,4,2,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,34,34,20,17,17,0,0,0,0] [3,3,3,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N068

namespace EFLM36Bulk.D004N069
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g130,[1,8,6,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[1,8,6,7,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[1,8,6,7,0,3,4,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,34,34,21,17,16,0,0,0,0] [3,3,3,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N069

namespace EFLM36Bulk.D004N070
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g113,[0,8,4,7,6,2,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[5,8,0,7,6,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[1,8,6,7,0,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[1,8,6,7,0,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[5,8,0,7,6,1,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[0,8,5,7,1,6,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[0,8,6,7,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[2,8,6,7,1,0,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[2,8,6,7,1,0,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[0,8,6,7,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[7,2,5,1,8,6,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[2,8,6,7,0,4,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[2,8,6,7,3,0,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[1,8,6,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[7,3,0,2,8,6,4,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[1,8,6,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[1,8,6,7,3,0,4,2,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [36,35,34,20,17,16,0,0,0,0] [3,2,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N070
