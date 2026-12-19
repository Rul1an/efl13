module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T100
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T106
public import EFL13.M36Tree.T107
@[expose] public section

namespace EFLM36Bulk.D002N160
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g830,[1,9,10,2,6,7,4,3,5,8,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,41,38,36,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N160

namespace EFLM36Bulk.D002N163
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g799,[9,2,7,10,3,0,8,6,1,5,4,11,12]⟩,⟨EFLM36Tree.T098.g799,[9,2,7,10,3,0,6,8,1,5,4,11,12]⟩,⟨EFLM36Tree.T107.g869,[9,0,1,10,5,2,4,7,8,6,3,11,12]⟩,⟨EFLM36Tree.T100.g812,[0,10,9,1,5,8,2,3,4,6,7,11,12]⟩,⟨EFLM36Tree.T107.g868,[1,10,9,0,5,8,2,6,3,4,7,11,12]⟩,⟨EFLM36Tree.T100.g813,[9,1,0,10,5,2,6,7,8,3,4,11,12]⟩,⟨EFLM36Tree.T107.g869,[1,10,9,0,5,8,3,6,2,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,false,false,true,true,false,false]] 9 [42,40,36,36,34,33,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N163

namespace EFLM36Bulk.D002N164
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T100.g810,[6,10,9,0,2,1,3,4,5,8,7,11,12]⟩,⟨EFLM36Tree.T100.g810,[6,10,9,0,2,1,4,3,5,8,7,11,12]⟩,⟨EFLM36Tree.T098.g795,[7,10,9,8,3,1,0,5,4,2,6,11,12]⟩,⟨EFLM36Tree.T106.g859,[0,10,9,7,5,6,3,4,2,1,8,11,12]⟩,⟨EFLM36Tree.T100.g810,[0,10,9,6,5,8,4,3,2,1,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [42,40,36,36,35,33,32,0,0] [0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N164

namespace EFLM36Bulk.D002N165
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T100.g809,[6,9,10,0,2,1,5,3,4,8,7,11,12]⟩,⟨EFLM36Tree.T100.g811,[6,10,9,0,2,1,5,4,3,8,7,11,12]⟩,⟨EFLM36Tree.T098.g797,[7,10,9,8,3,1,4,5,0,2,6,11,12]⟩,⟨EFLM36Tree.T098.g797,[9,8,7,10,3,0,4,2,1,5,6,11,12]⟩,⟨EFLM36Tree.T100.g811,[10,6,0,9,5,4,2,1,8,3,7,11,12]⟩,⟨EFLM36Tree.T100.g809,[10,0,6,9,2,4,5,8,1,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,true,false,false,true,false,false,false]] 9 [42,40,37,36,34,33,32,0,0] [0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N165

namespace EFLM36Bulk.D002N166
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g857,[0,10,9,8,5,6,4,2,3,1,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false]] 9 [42,40,37,36,35,32,32,0,0] [0,1,0,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N166

namespace EFLM36Bulk.D002N167
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g858,[10,8,0,9,5,2,3,4,6,7,1,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [42,40,37,37,34,32,32,0,0] [0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N167

namespace EFLM36Bulk.D002N168
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g861,[0,10,9,1,5,6,3,4,2,7,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[0,10,9,1,5,6,4,2,3,7,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[7,10,9,6,3,1,4,5,0,2,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[0,10,9,1,5,6,2,4,3,7,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[7,10,9,6,3,1,5,4,0,2,8,11,12]⟩,⟨EFLM36Tree.T098.g796,[7,10,9,6,3,1,0,5,4,2,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,false,true,false,false,false]] 9 [42,41,36,36,34,33,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N168

namespace EFLM36Bulk.D002N169
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g808,[6,10,9,7,2,1,5,4,3,0,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false]] 9 [42,41,36,36,35,32,32,0,0] [0,0,1,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N169

namespace EFLM36Bulk.D002N170
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g807,[7,9,10,6,3,1,2,4,5,8,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false]] 9 [42,41,37,36,34,32,32,0,0] [0,0,0,1,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N170

namespace EFLM36Bulk.D002N179
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T107.g869,[9,1,0,10,5,2,8,4,7,6,3,11,12]⟩,⟨EFLM36Tree.T098.g799,[9,7,2,10,3,0,1,6,8,5,4,11,12]⟩,⟨EFLM36Tree.T100.g813,[9,0,1,10,5,2,8,6,7,4,3,11,12]⟩,⟨EFLM36Tree.T107.g869,[1,9,10,0,5,8,2,3,6,4,7,11,12]⟩,⟨EFLM36Tree.T100.g812,[0,9,10,1,5,8,4,2,3,6,7,11,12]⟩,⟨EFLM36Tree.T107.g868,[1,9,10,0,5,8,3,2,6,4,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,false,false,false,false,true,true,false,false]] 9 [44,40,36,34,34,33,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N179

namespace EFLM36Bulk.D002N180
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T100.g811,[6,9,10,0,2,1,3,5,4,8,7,11,12]⟩,⟨EFLM36Tree.T100.g809,[6,10,9,0,2,1,4,5,3,8,7,11,12]⟩,⟨EFLM36Tree.T098.g797,[7,9,10,8,3,1,0,4,5,2,6,11,12]⟩,⟨EFLM36Tree.T098.g797,[9,7,8,10,3,0,1,4,2,5,6,11,12]⟩,⟨EFLM36Tree.T100.g809,[10,6,0,9,2,4,1,5,8,3,7,11,12]⟩,⟨EFLM36Tree.T100.g811,[10,0,6,9,5,4,8,2,1,3,7,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,false,false,true,false,true,false,false,false]] 9 [44,40,36,35,34,33,32,0,0] [0,1,1,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N180

namespace EFLM36Bulk.D002N181
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g858,[10,0,8,9,5,2,6,3,4,7,1,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [44,40,36,35,35,32,32,0,0] [0,1,1,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N181
