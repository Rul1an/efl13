module
public import EFL13.M36Bulk.H09B023
public import EFL13.M36Bulk.H09B024
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T033
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T038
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
public import EFL13.M36Tree.T052
public import EFL13.M36Tree.T053
public import EFL13.M36Tree.T054
public import EFL13.M36Tree.T057
@[expose] public section

namespace EFLM36Bulk.D003N311
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false]] 10 [37,34,20,18,17,16,16,0,0,0] [2,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false],[false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N312.done,EFLM36Bulk.D003N313.done,EFLM36Bulk.D003N314.done,EFLM36Bulk.D003N315.done,EFLM36Bulk.D003N316.done,EFLM36Bulk.D003N317.done,EFLM36Bulk.D003N318.done,EFLM36Bulk.D003N319.done,EFLM36Bulk.D003N320.done,EFLM36Bulk.D003N321.done,EFLM36Bulk.D003N322.done,True.intro⟩
end EFLM36Bulk.D003N311

namespace EFLM36Bulk.D003N323
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g347,[9,0,7,6,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[6,9,0,8,7,2,4,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[6,9,0,8,7,2,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[9,0,7,2,8,5,4,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[9,0,7,2,8,3,4,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[9,0,7,1,8,3,4,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[5,8,0,9,6,1,4,3,2,7,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[7,1,9,0,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,34,20,19,16,16,16,0,0,0] [2,3,1,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N323

namespace EFLM36Bulk.D003N324
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T045.g373,[0,9,4,8,7,6,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[0,9,4,8,7,6,3,2,5,1,10,11,12]⟩,⟨EFLM36Tree.T045.g371,[0,9,4,8,7,6,3,2,1,5,10,11,12]⟩,⟨EFLM36Tree.T054.g440,[0,8,4,9,1,5,2,3,6,7,10,11,12]⟩,⟨EFLM36Tree.T057.g467,[0,8,3,9,1,6,2,5,4,7,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[0,9,4,8,6,5,3,2,1,7,10,11,12]⟩,⟨EFLM36Tree.T054.g439,[0,8,4,9,6,5,2,3,1,7,10,11,12]⟩,⟨EFLM36Tree.T038.g312,[7,0,9,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false]] 10 [37,34,21,18,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N324

namespace EFLM36Bulk.D003N325
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,35,20,18,16,16,16,0,0,0] [2,2,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false],[false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N326.done,EFLM36Bulk.D003N327.done,EFLM36Bulk.D003N328.done,EFLM36Bulk.D003N329.done,EFLM36Bulk.D003N330.done,EFLM36Bulk.D003N331.done,EFLM36Bulk.D003N332.done,True.intro⟩
end EFLM36Bulk.D003N325

namespace EFLM36Bulk.D003N334
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T033.g271,[9,0,7,6,8,5,1,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T044.g359,[9,1,7,6,8,5,0,4,2,3,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[9,1,7,0,8,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[0,9,7,8,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g403,[1,9,7,8,0,5,3,2,4,6,10,11,12]⟩,⟨EFLM36Tree.T048.g395,[9,1,7,6,8,5,2,3,0,4,10,11,12]⟩,⟨EFLM36Tree.T043.g355,[9,0,7,6,8,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [36,34,22,17,17,16,16,0,0,0] [3,3,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N334

namespace EFLM36Bulk.D003N335
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g347,[0,7,9,8,6,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[9,0,6,7,8,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[0,7,9,8,2,4,3,1,5,6,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[0,7,9,8,2,4,5,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[0,7,9,8,1,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[0,7,9,8,1,4,5,2,3,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[8,0,5,6,9,4,1,2,3,7,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false]] 10 [36,35,22,17,16,16,16,0,0,0] [3,2,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N335

namespace EFLM36Bulk.D003N336
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T042.g347,[7,0,9,6,8,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[0,9,6,8,7,4,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[0,9,6,8,7,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T043.g352,[7,0,9,2,8,4,5,6,1,3,10,11,12]⟩,⟨EFLM36Tree.T043.g351,[7,0,9,2,8,4,3,6,1,5,10,11,12]⟩,⟨EFLM36Tree.T044.g361,[7,0,9,1,8,4,3,5,2,6,10,11,12]⟩,⟨EFLM36Tree.T057.g464,[0,8,5,9,6,4,1,3,2,7,10,11,12]⟩,⟨EFLM36Tree.T044.g362,[7,0,9,1,8,4,5,2,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false]] 10 [37,34,22,17,16,16,16,0,0,0] [2,3,0,1,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N336

namespace EFLM36Bulk.D003N337
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T053.g434,[7,0,9,1,8,4,5,6,2,3,10,11,12]⟩,⟨EFLM36Tree.T057.g470,[7,1,9,0,8,4,3,6,2,5,10,11,12]⟩,⟨EFLM36Tree.T052.g423,[7,0,9,5,8,4,2,1,3,6,10,11,12]⟩,⟨EFLM36Tree.T053.g431,[0,7,9,8,2,4,3,5,6,1,10,11,12]⟩,⟨EFLM36Tree.T057.g469,[1,7,9,8,2,4,5,0,3,6,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] 10 [37,35,22,16,16,16,16,0,0,0] [2,2,0,2,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N337

namespace EFLM36Bulk.D003N339
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g291,[9,0,6,7,8,4,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[0,9,6,7,8,5,4,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[9,0,6,7,8,4,5,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T043.g357,[7,9,6,0,8,1,5,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[9,7,0,1,8,2,3,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[0,5,8,9,7,6,1,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[7,9,0,1,8,3,2,4,6,5,10,11,12]⟩,⟨EFLM36Tree.T039.g323,[5,0,8,9,7,1,6,3,4,2,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[6,0,8,9,7,2,4,1,5,3,10,11,12]⟩,⟨EFLM36Tree.T046.g380,[6,0,8,9,7,2,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[9,7,0,2,8,5,3,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T049.g406,[7,9,0,2,8,3,5,6,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g391,[6,0,8,9,7,2,4,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[9,7,6,0,8,5,4,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[6,0,8,9,7,2,4,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T042.g347,[7,9,6,0,8,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T048.g398,[0,6,8,9,7,4,2,3,5,1,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,false,true,true,false,false,false,false]] 10 [38,32,20,18,17,17,16,0,0,0] [2,4,1,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N339

namespace EFLM36Bulk.D003N340
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[0,9,7,6,8,5,4,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[9,7,6,0,8,5,2,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[6,0,8,9,7,2,4,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[6,0,8,9,7,2,4,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[6,0,8,9,7,2,4,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[0,6,8,9,7,4,2,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,false,true,true,false,false,false,false,false]] 10 [38,32,20,19,17,16,16,0,0,0] [2,4,1,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N340

namespace EFLM36Bulk.D003N341
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[9,0,7,6,8,4,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[7,9,6,0,8,2,5,3,4,1,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[0,6,8,9,7,4,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g399,[0,6,8,9,7,4,2,3,5,1,10,11,12]⟩,⟨EFLM36Tree.T047.g388,[0,6,8,9,7,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T047.g385,[6,0,8,9,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false]] 10 [38,32,21,18,17,16,16,0,0,0] [2,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N341

namespace EFLM36Bulk.D003N342
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T047.g384,[6,0,8,9,7,2,4,3,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false]] 10 [38,32,21,19,16,16,16,0,0,0] [2,4,0,0,2,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N342
