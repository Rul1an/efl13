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

namespace EFLM36Bulk.D004N115
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g155,[7,0,3,2,1,8,4,6,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g155,[7,0,3,1,2,8,4,6,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,0,5,6,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,0,4,6,2,7,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,5,0,6,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,4,0,6,2,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[8,5,0,6,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,0,5,1,6,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g130,[8,5,0,1,6,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g135,[8,5,0,1,6,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g151,[7,5,1,0,3,8,2,6,4,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[7,3,0,5,1,8,6,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[7,0,3,5,1,8,4,6,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,4,0,2,6,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[7,3,0,1,5,8,6,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g114,[8,0,4,2,6,7,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T018.g153,[7,0,3,1,5,8,4,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [36,36,35,18,17,16,0,0,0,0] [3,3,2,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N115

namespace EFLM36Bulk.D004N116
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T018.g152,[7,0,3,1,2,8,4,5,6,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[8,0,3,6,1,7,5,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T015.g126,[8,0,3,1,6,7,5,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T018.g151,[7,0,3,5,1,8,4,2,6,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,36,35,19,16,16,0,0,0,0] [3,3,2,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N116

namespace EFLM36Bulk.D004N117
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T016.g137,[8,1,6,2,0,7,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g116,[8,1,6,2,0,7,4,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,2,6,1,0,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[8,2,6,1,0,7,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[8,0,6,1,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[8,5,0,6,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[8,1,6,0,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g113,[8,0,4,6,2,7,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[8,1,6,0,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[8,5,0,6,1,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[8,0,6,1,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[8,0,5,1,6,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[2,7,5,8,6,1,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[3,7,0,8,6,2,4,5,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[8,1,6,3,0,7,4,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[8,2,6,0,4,7,5,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[8,2,6,3,0,7,5,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,36,34,18,17,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N117

namespace EFLM36Bulk.D004N118
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g132,[8,1,6,2,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[8,1,6,0,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[8,0,6,1,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[8,1,6,2,5,7,4,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,36,34,19,16,16,0,0,0,0] [2,3,3,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N118

namespace EFLM36Bulk.D004N119
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T010.g86,[1,6,8,5,7,0,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[1,5,8,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[1,6,8,5,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[1,5,8,6,7,0,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,6,8,5,7,2,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T010.g87,[1,5,8,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T009.g84,[1,5,8,6,7,2,3,0,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g104,[8,5,2,6,4,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g112,[8,5,0,4,6,7,2,1,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[8,0,3,6,1,7,5,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[3,6,8,0,7,2,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[2,6,8,5,7,1,4,0,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[8,5,2,6,1,7,0,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[8,0,3,6,2,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[8,5,2,6,4,7,3,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[8,4,0,6,2,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[8,0,4,1,6,7,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[2,6,8,5,7,0,3,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[1,7,4,8,6,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T018.g154,[7,1,4,0,3,8,5,6,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,36,35,18,16,16,0,0,0,0] [2,3,2,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N119

namespace EFLM36Bulk.D004N120
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g147,[6,1,8,0,2,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[6,2,8,4,3,7,5,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,2,8,0,1,7,5,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,1,8,2,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g147,[6,2,8,1,0,7,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[6,3,8,2,1,7,0,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[6,3,8,1,2,7,0,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T015.g133,[6,1,8,3,2,7,4,0,5,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[6,2,8,0,1,7,5,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[6,0,8,2,1,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g103,[6,2,8,3,4,7,5,0,1,9,10,11,12]⟩,⟨EFLM36Tree.T013.g110,[6,0,8,1,2,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g140,[6,1,8,5,0,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,7,4,6,8,5,3,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,7,4,6,8,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,2,8,0,3,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g127,[1,7,4,8,6,5,3,2,0,9,10,11,12]⟩,⟨EFLM36Tree.T015.g131,[1,7,4,8,6,0,3,2,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g139,[6,2,8,3,0,7,5,1,4,9,10,11,12]⟩,⟨EFLM36Tree.T015.g129,[6,2,8,1,4,7,5,3,0,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,37,34,18,16,16,0,0,0,0] [2,2,3,1,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N120

namespace EFLM36Bulk.D004N122
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g112,[8,4,6,0,5,7,1,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T012.g102,[8,6,4,2,5,7,3,0,1,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [38,36,32,18,17,17,0,0,0,0] [2,3,4,1,1,1,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N122

namespace EFLM36Bulk.D004N123
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T012.g104,[8,6,4,2,5,7,0,1,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,36,32,19,17,16,0,0,0,0] [2,3,4,0,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N123

namespace EFLM36Bulk.D004N124
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g116,[8,6,1,2,0,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,6,1,2,0,7,3,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g137,[8,6,2,1,0,7,3,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g109,[8,6,0,1,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g132,[8,6,2,1,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[8,0,5,6,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T013.g113,[8,4,0,6,2,7,1,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[8,6,1,0,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[8,0,5,6,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g144,[8,6,1,0,5,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g100,[8,5,0,1,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T010.g88,[8,6,0,1,5,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[2,5,7,8,6,1,0,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g136,[8,6,1,3,0,7,2,4,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[3,0,7,8,6,2,5,4,1,9,10,11,12]⟩,⟨EFLM36Tree.T016.g134,[8,6,2,3,0,7,1,5,4,9,10,11,12]⟩,⟨EFLM36Tree.T012.g108,[8,6,2,0,4,7,1,5,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,36,33,18,17,16,0,0,0,0] [2,3,3,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N124

namespace EFLM36Bulk.D004N125
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T015.g132,[8,6,1,2,0,7,4,5,3,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[8,6,1,0,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T010.g86,[8,6,0,1,5,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T015.g128,[8,6,1,2,5,7,4,0,3,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,36,33,19,16,16,0,0,0,0] [2,3,3,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N125

namespace EFLM36Bulk.D004N126
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T013.g113,[8,4,6,0,2,7,1,3,5,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[8,0,6,5,1,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[8,6,0,1,5,7,2,3,4,9,10,11,12]⟩,⟨EFLM36Tree.T017.g146,[8,0,6,5,1,7,3,2,4,9,10,11,12]⟩,⟨EFLM36Tree.T016.g141,[8,6,0,1,5,7,4,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[8,0,5,6,1,7,4,2,3,9,10,11,12]⟩,⟨EFLM36Tree.T011.g101,[8,5,0,1,6,7,2,4,3,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,0,7,8,1,6,5,3,2,9,10,11,12]⟩,⟨EFLM36Tree.T013.g115,[4,7,0,1,8,6,3,5,2,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false]] 10 [38,37,32,18,17,16,0,0,0,0] [2,2,4,1,1,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N126

namespace EFLM36Bulk.D004N127
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T017.g144,[8,6,0,1,5,7,3,4,2,9,10,11,12]⟩,⟨EFLM36Tree.T016.g138,[8,6,0,2,5,7,3,1,4,9,10,11,12]⟩]
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [38,37,32,19,16,16,0,0,0,0] [2,2,4,0,2,2,0,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D004N127
