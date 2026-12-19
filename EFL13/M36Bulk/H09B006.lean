module
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T098
public import EFL13.M36Tree.T099
public import EFL13.M36Tree.T102
public import EFL13.M36Tree.T105
public import EFL13.M36Tree.T106
public import EFL13.M36Tree.T108
@[expose] public section

namespace EFLM36Bulk.D002N147
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g827,[1,9,10,8,6,7,3,4,0,5,2,11,12]⟩,⟨EFLM36Tree.T105.g856,[1,9,10,8,6,7,3,4,2,5,0,11,12]⟩,⟨EFLM36Tree.T105.g856,[1,9,10,8,7,6,3,4,2,5,0,11,12]⟩,⟨EFLM36Tree.T102.g827,[10,8,1,9,0,5,3,4,6,7,2,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[false,false,true,true,false,false,false,false,false]] 9 [40,40,37,37,34,34,32,0,0] [1,1,0,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N147

namespace EFLM36Bulk.D002N148
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T108.g876,[0,9,10,3,7,4,1,2,5,6,8,11,12]⟩,⟨EFLM36Tree.T108.g875,[0,9,10,3,7,4,1,5,2,6,8,11,12]⟩,⟨EFLM36Tree.T099.g801,[1,10,9,2,6,7,4,5,3,0,8,11,12]⟩,⟨EFLM36Tree.T099.g801,[1,10,9,2,6,7,5,4,3,0,8,11,12]⟩,⟨EFLM36Tree.T098.g800,[1,9,10,2,6,7,0,5,3,4,8,11,12]⟩,⟨EFLM36Tree.T098.g800,[1,10,9,2,6,7,3,4,0,5,8,11,12]⟩,⟨EFLM36Tree.T099.g801,[1,9,10,2,6,7,3,0,5,4,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,false,false,true,false,false]] 9 [41,40,36,36,34,34,33,0,0] [0,1,1,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N148

namespace EFLM36Bulk.D002N149
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g798,[6,10,9,7,1,2,4,5,3,0,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[6,10,9,7,1,2,5,4,3,0,8,11,12]⟩,⟨EFLM36Tree.T098.g796,[6,10,9,7,1,2,0,5,3,4,8,11,12]⟩,⟨EFLM36Tree.T106.g861,[1,10,9,0,6,7,3,4,5,2,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[1,10,9,0,6,7,2,4,5,3,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,40,36,36,35,34,32,0,0] [0,1,1,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N149

namespace EFLM36Bulk.D002N150
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T098.g796,[6,9,10,7,1,2,3,4,0,5,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[6,9,10,7,1,2,3,0,5,4,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[1,9,10,0,6,7,5,3,2,4,8,11,12]⟩,⟨EFLM36Tree.T106.g861,[1,9,10,0,6,7,5,2,3,4,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,false,false,false,false]] 9 [41,40,37,36,34,34,32,0,0] [0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N150

namespace EFLM36Bulk.D002N151
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T102.g828,[1,9,10,2,6,7,3,4,0,5,8,11,12]⟩,⟨EFLM36Tree.T102.g829,[1,9,10,2,6,7,3,0,5,4,8,11,12]⟩,⟨EFLM36Tree.T102.g829,[1,9,10,2,6,7,0,3,5,4,8,11,12]⟩,⟨EFLM36Tree.T102.g828,[1,10,9,2,6,7,0,5,3,4,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,true,false,false,false,false,false,false,false]] 9 [41,41,36,36,34,34,32,0,0] [0,0,1,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N151

namespace EFLM36Bulk.D002N153
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T108.g876,[9,0,3,10,1,2,7,4,8,5,6,11,12]⟩,⟨EFLM36Tree.T099.g801,[10,1,2,9,5,4,6,7,8,0,3,11,12]⟩,⟨EFLM36Tree.T099.g801,[9,1,2,10,0,3,6,7,8,5,4,11,12]⟩,⟨EFLM36Tree.T099.g801,[10,1,2,9,4,5,6,7,8,0,3,11,12]⟩,⟨EFLM36Tree.T098.g800,[10,1,2,9,4,3,6,7,8,0,5,11,12]⟩,⟨EFLM36Tree.T099.g801,[9,1,2,10,3,0,6,7,8,5,4,11,12]⟩,⟨EFLM36Tree.T098.g800,[10,1,2,9,3,4,6,7,8,0,5,11,12]⟩,⟨EFLM36Tree.T098.g800,[9,1,2,10,0,5,6,7,8,3,4,11,12]⟩,⟨EFLM36Tree.T108.g875,[9,0,3,10,1,5,7,4,8,2,6,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[false,false,false,false,false,true,true,false,false]] 9 [40,40,38,36,34,33,33,0,0] [1,1,0,1,1,1,1,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N153

namespace EFLM36Bulk.D002N154
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g861,[10,1,0,9,3,4,6,7,5,2,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[10,6,7,9,4,5,1,2,3,0,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[10,1,0,9,4,2,6,7,5,3,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[10,6,7,9,5,4,1,2,3,0,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[10,1,0,9,2,4,6,7,5,3,8,11,12]⟩,⟨EFLM36Tree.T098.g796,[10,6,7,9,0,5,1,2,3,4,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[false,false,false,false,true,true,false,false,false]] 9 [40,40,38,36,35,33,32,0,0] [1,1,0,1,0,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N154

namespace EFLM36Bulk.D002N155
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g861,[10,0,1,9,3,4,6,5,7,2,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[10,7,6,9,4,5,1,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[10,0,1,9,4,2,6,5,7,3,8,11,12]⟩,⟨EFLM36Tree.T098.g798,[10,7,6,9,5,4,1,3,2,0,8,11,12]⟩,⟨EFLM36Tree.T106.g860,[10,0,1,9,2,4,6,5,7,3,8,11,12]⟩,⟨EFLM36Tree.T098.g796,[10,7,6,9,0,5,1,3,2,4,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[false,false,false,true,false,true,false,false,false]] 9 [40,40,38,37,34,33,32,0,0] [1,1,0,0,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N155

namespace EFLM36Bulk.D002N156
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T099.g808,[10,6,7,9,5,4,1,2,3,0,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false]] 9 [40,40,38,37,35,32,32,0,0] [1,1,0,0,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N156

namespace EFLM36Bulk.D002N157
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g862,[1,9,10,2,7,6,4,5,3,8,0,11,12]⟩,⟨EFLM36Tree.T106.g862,[1,10,9,2,7,6,4,3,5,8,0,11,12]⟩,⟨EFLM36Tree.T099.g802,[1,9,10,2,6,7,4,0,5,8,3,11,12]⟩,⟨EFLM36Tree.T099.g802,[9,1,2,10,4,0,6,7,8,5,3,11,12]⟩,⟨EFLM36Tree.T106.g862,[10,1,2,9,4,3,7,6,8,5,0,11,12]⟩,⟨EFLM36Tree.T106.g862,[10,2,1,9,4,3,7,8,6,5,0,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,false,false,true,false,false,false]] 9 [41,40,38,36,34,33,32,0,0] [0,1,0,1,1,1,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N157

namespace EFLM36Bulk.D002N158
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g863,[1,10,9,0,6,7,4,3,5,2,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false]] 9 [41,40,38,36,35,32,32,0,0] [0,1,0,1,0,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N158

namespace EFLM36Bulk.D002N159
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T106.g863,[1,9,10,0,6,7,4,5,3,2,8,11,12]⟩]
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false]] 9 [41,40,38,37,34,32,32,0,0] [0,1,0,0,1,2,2,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D002N159
