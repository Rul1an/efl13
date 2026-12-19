module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T009
public import EFL13.M36Tree.T010
public import EFL13.M36Tree.T011
public import EFL13.M36Tree.T012
public import EFL13.M36Tree.T013
public import EFL13.M36Tree.T015
public import EFL13.M36Tree.T016
public import EFL13.M36Tree.T017
public import EFL13.M36Tree.T018
@[expose] public section

namespace EFLM36Bulk.D004N071
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g141,[1,8,6,7,0,5,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[0,8,6,7,1,5,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[1,8,6,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[1,8,6,7,2,5,4,3,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [36,35,34,21,16,16,0,0,0,0] [3,2,3,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N071

namespace EFLM36Bulk.D004N072
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g140,[1,6,8,7,5,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[2,6,8,7,1,0,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[2,6,8,7,3,4,5,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[7,1,4,5,8,6,3,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[2,6,8,7,3,0,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[1,6,8,7,2,0,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[7,1,4,0,8,6,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[2,6,8,7,0,1,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[3,6,8,7,2,1,0,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[0,6,8,7,2,1,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[3,6,8,7,1,2,0,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[0,6,8,7,1,2,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[2,6,8,7,1,4,5,3,0,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[1,6,8,7,3,2,4,0,5,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [36,35,35,20,16,16,0,0,0,0] [3,2,2,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N072

namespace EFLM36Bulk.D004N073
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g135,[5,8,0,7,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[4,8,0,7,2,6,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[0,8,4,7,2,6,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[5,8,0,7,1,6,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[0,8,5,7,1,6,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[0,7,3,8,2,1,4,6,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[0,7,3,8,1,2,4,6,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g151,[5,7,1,8,0,3,2,6,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[3,7,0,8,5,1,6,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[0,7,3,8,5,1,4,6,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[3,7,0,8,1,5,6,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[0,7,3,8,1,5,4,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,34,34,20,17,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N073

namespace EFLM36Bulk.D004N074
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g126,[0,8,3,7,1,6,5,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g152,[0,7,3,8,1,2,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T018.g151,[0,7,3,8,5,1,4,2,6,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,34,34,21,16,16,0,0,0,0] [2,3,3,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N074

namespace EFLM36Bulk.D004N075
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g112,[4,0,8,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[6,2,8,4,5,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[6,2,8,4,5,7,0,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[5,1,8,0,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[6,1,8,0,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[5,8,2,7,6,1,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[6,3,8,1,0,7,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[0,8,3,7,6,2,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[6,3,8,2,0,7,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[6,0,8,2,4,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[6,1,8,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[6,2,8,1,5,7,4,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[5,1,8,0,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[0,8,4,7,1,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[7,1,4,0,8,6,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[6,2,8,0,5,7,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[6,1,8,2,5,7,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[5,1,8,2,6,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[5,1,8,2,6,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[1,7,4,8,0,3,5,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,35,34,20,16,16,0,0,0,0] [2,2,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N075

namespace EFLM36Bulk.D004N079
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g112,[4,8,6,0,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[6,8,4,2,5,7,3,0,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [38,34,32,20,17,17,0,0,0,0] [2,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N079

namespace EFLM36Bulk.D004N080
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g104,[6,8,4,2,5,7,0,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,34,32,21,17,16,0,0,0,0] [2,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N080

namespace EFLM36Bulk.D004N081
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g116,[6,8,1,2,0,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[6,8,1,2,0,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[6,8,2,1,0,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[6,8,0,1,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[6,8,2,1,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[0,8,5,6,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g113,[4,8,0,6,2,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[6,8,1,0,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[0,8,5,6,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[6,8,1,0,5,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[5,8,0,1,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[6,8,0,1,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[5,2,7,8,6,1,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[6,8,1,3,0,7,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[0,3,7,8,6,2,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[6,8,2,3,0,7,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[6,8,2,0,4,7,1,5,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,34,33,20,17,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N081

namespace EFLM36Bulk.D004N082
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g132,[6,8,1,2,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[6,8,1,0,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[6,8,0,1,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[6,8,1,2,5,7,4,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,34,33,21,16,16,0,0,0,0] [2,3,3,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N082

namespace EFLM36Bulk.D004N083
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g113,[4,8,6,0,2,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[0,8,6,5,1,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[6,8,0,1,5,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[0,8,6,5,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[6,8,0,1,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[0,8,5,6,1,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[5,8,0,1,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[0,4,7,8,1,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[7,4,0,1,8,6,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [38,35,32,20,17,16,0,0,0,0] [2,2,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N083

namespace EFLM36Bulk.D004N084
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g144,[6,8,0,1,5,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[6,8,0,2,5,7,3,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,35,32,21,16,16,0,0,0,0] [2,2,4,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N084

namespace EFLM36Bulk.D004N085
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g112,[4,8,0,6,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[6,8,2,4,5,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[6,8,2,4,5,7,0,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[5,8,1,0,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[6,8,1,0,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[5,2,8,7,6,1,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[6,8,3,1,0,7,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[0,3,8,7,6,2,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[6,8,3,2,0,7,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[6,8,0,2,4,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[6,8,1,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[6,8,2,1,5,7,4,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[5,8,1,0,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[0,4,8,7,1,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[7,4,1,0,8,6,3,5,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[6,8,2,0,5,7,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[6,8,1,2,5,7,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[5,8,1,2,6,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[5,8,1,2,6,7,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[1,4,7,8,0,3,5,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [38,35,33,20,16,16,0,0,0,0] [2,2,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N085
