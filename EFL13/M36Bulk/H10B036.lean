module
public import EFL13.M36Bulk.H09B019
public import EFL13.M36Bulk.H09B020
public import EFL13.M36Bulk.H09B021
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T044
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
@[expose] public section

namespace EFLM36Bulk.D003N235
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T037.g308,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,32,20,19,19,16,16,0,0,0] [3,4,1,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N235

namespace EFLM36Bulk.D003N236
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g295,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[9,7,5,6,8,1,2,4,0,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false]] 10 [36,32,21,18,18,17,16,0,0,0] [3,4,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N236

namespace EFLM36Bulk.D003N237
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[9,5,7,6,8,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [36,32,21,19,18,16,16,0,0,0] [3,4,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N237

namespace EFLM36Bulk.D003N238
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false]] 10 [36,33,20,18,18,17,16,0,0,0] [3,3,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false],[false,false,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false],[false,true,true,false,false,true,false,false,false],[false,true,true,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false],[true,false,true,false,false,true,false,false,false],[true,false,true,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false],[true,true,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N239.done,EFLM36Bulk.D003N240.done,EFLM36Bulk.D003N241.done,EFLM36Bulk.D003N242.done,EFLM36Bulk.D003N243.done,EFLM36Bulk.D003N244.done,EFLM36Bulk.D003N245.done,EFLM36Bulk.D003N246.done,EFLM36Bulk.D003N247.done,EFLM36Bulk.D003N248.done,EFLM36Bulk.D003N249.done,EFLM36Bulk.D003N250.done,EFLM36Bulk.D003N251.done,EFLM36Bulk.D003N252.done,True.intro⟩
end EFLM36Bulk.D003N238

namespace EFLM36Bulk.D003N253
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T032.g269,[9,7,0,6,8,4,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[9,7,0,6,8,3,5,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T044.g360,[9,7,0,6,8,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T047.g386,[9,7,1,0,8,2,5,3,4,6,10,11,12]⟩,⟨EFLM36Tree.T047.g390,[9,7,1,0,8,3,5,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T046.g381,[2,7,9,8,0,6,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T042.g350,[9,7,0,6,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T039.g325,[1,7,9,8,0,5,4,3,2,6,10,11,12]⟩,⟨EFLM36Tree.T049.g401,[1,7,9,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g393,[1,7,9,8,6,5,3,2,4,0,10,11,12]⟩,⟨EFLM36Tree.T042.g349,[9,7,0,6,8,3,4,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [36,33,20,19,18,16,16,0,0,0] [3,3,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N253

namespace EFLM36Bulk.D003N254
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T033.g271,[9,7,0,6,8,5,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[9,7,1,6,8,5,0,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[9,7,1,0,8,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[0,7,9,8,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[1,7,9,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[9,7,1,6,8,5,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[9,7,0,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false]] 10 [36,33,21,18,18,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N254

namespace EFLM36Bulk.D003N255
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[0,6,9,7,8,5,1,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T035.g291,[9,6,0,7,8,4,1,2,5,3,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[9,6,0,7,8,4,1,2,5,3,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[9,0,7,1,8,2,4,6,3,5,10,11,12]⟩,⟨EFLM36Tree.T043.g357,[7,6,9,0,8,1,2,3,5,4,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[0,8,5,9,7,6,3,4,1,2,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[6,8,0,9,7,2,1,5,4,3,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[7,0,9,1,8,3,4,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[6,8,0,9,7,2,3,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[5,8,0,9,7,1,3,4,6,2,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[9,6,7,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[6,8,0,9,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[9,0,7,2,8,5,6,4,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[6,8,0,9,7,2,3,5,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[7,0,9,2,8,3,6,4,5,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[0,8,6,9,7,4,3,5,2,1,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[7,6,9,0,8,4,2,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false]] 10 [37,32,20,18,18,17,16,0,0,0] [2,4,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N255

namespace EFLM36Bulk.D003N256
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[0,7,9,6,8,5,4,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[9,6,7,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[6,8,0,9,7,2,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[6,8,0,9,7,2,4,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[6,8,0,9,7,2,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[0,8,6,9,7,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,32,20,19,18,16,16,0,0,0] [2,4,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N256

namespace EFLM36Bulk.D003N257
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g290,[0,6,9,7,8,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[0,8,4,9,7,6,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T045.g373,[0,8,4,9,7,6,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[0,8,4,9,7,6,3,2,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,32,21,18,18,16,16,0,0,0] [2,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N257

namespace EFLM36Bulk.D003N258
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,33,20,18,18,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N259.done,EFLM36Bulk.D003N260.done,EFLM36Bulk.D003N261.done,EFLM36Bulk.D003N262.done,EFLM36Bulk.D003N263.done,EFLM36Bulk.D003N264.done,EFLM36Bulk.D003N265.done,EFLM36Bulk.D003N266.done,True.intro⟩
end EFLM36Bulk.D003N258

namespace EFLM36Bulk.D003N268
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g293,[9,5,7,6,8,1,0,2,4,3,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[9,7,5,6,8,4,2,0,1,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [36,32,22,18,17,17,16,0,0,0] [3,4,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N268

namespace EFLM36Bulk.D003N269
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[9,7,5,6,8,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,32,22,19,17,16,16,0,0,0] [3,4,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N269
