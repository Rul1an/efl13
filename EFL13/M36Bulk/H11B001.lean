module
public import EFL13.M36Bulk.H10B002
public import EFL13.M36Bulk.H10B003
public import EFL13.M36Bulk.H10B004
public import EFL13.M36Bulk.H10B005
public import EFL13.M36Bulk.H10B006
public import EFL13.M36Bulk.H10B007
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T112
public import EFL13.M36Tree.T113
public import EFL13.M36Tree.T114
public import EFL13.M36Tree.T115
public import EFL13.M36Tree.T116
public import EFL13.M36Tree.T119
public import EFL13.M36Tree.T121
public import EFL13.M36Tree.T123
public import EFL13.M36Tree.T125
public import EFL13.M36Tree.T126
public import EFL13.M36Tree.T127
@[expose] public section

namespace EFLM36Bulk.D001N024
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T119.g964,[9,10,11,3,4,5,0,1,6,7,2,8,12]⟩,⟨EFLM36Tree.T119.g961,[9,10,11,3,4,5,0,6,1,7,2,8,12]⟩,⟨EFLM36Tree.T112.g911,[10,9,11,3,4,5,1,6,2,0,7,8,12]⟩,⟨EFLM36Tree.T112.g911,[10,9,11,3,4,5,1,6,0,7,2,8,12]⟩,⟨EFLM36Tree.T113.g913,[10,9,11,3,4,5,0,6,7,1,2,8,12]⟩,⟨EFLM36Tree.T112.g911,[9,10,11,3,4,5,6,1,2,0,7,8,12]⟩,⟨EFLM36Tree.T112.g911,[9,10,11,3,4,5,6,1,0,7,2,8,12]⟩,⟨EFLM36Tree.T113.g913,[9,10,11,3,4,5,6,0,7,1,2,8,12]⟩,⟨EFLM36Tree.T114.g925,[9,10,11,2,3,4,5,6,7,1,0,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,false,true,false,false,false,false,false]] 11 [16,11,11,11,10,9,8,8,8,8,0] [4,0,0,0,1,1,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N024

namespace EFLM36Bulk.D001N025
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T112.g910,[9,10,11,3,4,5,6,1,2,0,7,8,12]⟩,⟨EFLM36Tree.T112.g910,[9,10,11,3,4,5,6,1,0,7,2,8,12]⟩,⟨EFLM36Tree.T112.g910,[9,10,11,3,4,5,6,0,7,1,2,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false]] 11 [16,11,11,11,11,8,8,8,8,8,0] [4,0,0,0,0,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N025

namespace EFLM36Bulk.D001N026
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false]] 11 [17,10,10,10,10,9,9,9,8,8,0] [3,1,1,1,1,1,1,1,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,false,false,true,true,false],[false,false,false,false,true,true,false,true,false,false],[false,false,false,false,true,true,true,false,false,false],[true,false,false,false,false,false,false,true,true,false],[true,false,false,false,true,false,false,true,false,false],[true,false,false,false,true,true,false,false,false,false],[true,true,false,false,false,false,false,true,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N027.done,EFLM36Bulk.D001N028.done,EFLM36Bulk.D001N033.done,EFLM36Bulk.D001N034.done,EFLM36Bulk.D001N035.done,EFLM36Bulk.D001N041.done,EFLM36Bulk.D001N042.done,EFLM36Bulk.D001N043.done,EFLM36Bulk.D001N044.done,True.intro⟩
end EFLM36Bulk.D001N026

namespace EFLM36Bulk.D001N045
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false]] 11 [17,11,10,10,10,9,9,8,8,8,0] [3,0,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,false,true,true,true,false],[false,false,false,false,true,false,true,true,false,false],[false,false,false,false,true,true,true,false,false,false],[false,true,false,false,false,false,true,true,false,false],[false,true,false,false,true,false,true,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N046.done,EFLM36Bulk.D001N047.done,EFLM36Bulk.D001N048.done,EFLM36Bulk.D001N049.done,EFLM36Bulk.D001N050.done,EFLM36Bulk.D001N051.done,EFLM36Bulk.D001N052.done,EFLM36Bulk.D001N053.done,EFLM36Bulk.D001N054.done,True.intro⟩
end EFLM36Bulk.D001N045

namespace EFLM36Bulk.D001N055
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false]] 11 [17,11,11,10,10,9,8,8,8,8,0] [3,0,0,1,1,1,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,false,false,true,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N056.done,EFLM36Bulk.D001N057.done,EFLM36Bulk.D001N058.done,EFLM36Bulk.D001N059.done,EFLM36Bulk.D001N060.done,EFLM36Bulk.D001N061.done,True.intro⟩
end EFLM36Bulk.D001N055

namespace EFLM36Bulk.D001N062
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g930,[10,9,11,4,5,6,0,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T115.g930,[10,9,11,4,5,6,0,2,1,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1021,[10,9,11,3,4,5,2,6,1,7,8,0,12]⟩,⟨EFLM36Tree.T115.g930,[10,9,11,4,5,6,0,1,2,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1021,[10,9,11,3,4,5,2,1,7,6,8,0,12]⟩,⟨EFLM36Tree.T126.g1023,[10,9,11,3,4,5,1,7,6,2,0,8,12]⟩,⟨EFLM36Tree.T116.g941,[10,9,11,3,4,5,6,1,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1009,[10,9,11,2,3,4,5,1,7,0,6,8,12]⟩]
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [17,11,11,11,10,8,8,8,8,8,0] [3,0,0,0,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N062

namespace EFLM36Bulk.D001N064
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [16,10,10,10,9,9,9,8,8,8,0] [4,1,1,1,1,1,1,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,true,true,true,false],[false,false,false,true,true,false,true,true,false,false],[false,false,false,true,true,true,true,false,false,false],[true,false,false,false,false,false,true,true,true,false],[true,false,false,true,false,false,true,true,false,false],[true,false,false,true,true,false,true,false,false,false],[true,false,false,true,true,true,false,false,false,false],[true,true,false,false,false,false,true,true,false,false],[true,true,false,true,false,false,true,false,false,false],[true,true,false,true,true,false,false,false,false,false],[true,true,true,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N065.done,EFLM36Bulk.D001N066.done,EFLM36Bulk.D001N067.done,EFLM36Bulk.D001N068.done,EFLM36Bulk.D001N069.done,EFLM36Bulk.D001N070.done,EFLM36Bulk.D001N071.done,EFLM36Bulk.D001N072.done,EFLM36Bulk.D001N073.done,EFLM36Bulk.D001N074.done,EFLM36Bulk.D001N075.done,EFLM36Bulk.D001N076.done,True.intro⟩
end EFLM36Bulk.D001N064

namespace EFLM36Bulk.D001N077
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false]] 11 [16,11,10,10,9,9,8,8,8,8,0] [4,0,1,1,1,1,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,true,false],[false,false,false,true,false,true,true,true,false,false],[false,false,false,true,true,true,true,false,false,false],[false,true,false,false,false,true,true,true,false,false],[false,true,false,true,false,true,true,false,false,false],[false,true,false,true,true,true,false,false,false,false],[false,true,true,false,false,true,true,false,false,false],[false,true,true,true,false,true,false,false,false,false],[false,true,true,true,true,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N078.done,EFLM36Bulk.D001N079.done,EFLM36Bulk.D001N080.done,EFLM36Bulk.D001N081.done,EFLM36Bulk.D001N082.done,EFLM36Bulk.D001N083.done,EFLM36Bulk.D001N084.done,EFLM36Bulk.D001N085.done,EFLM36Bulk.D001N086.done,True.intro⟩
end EFLM36Bulk.D001N077

namespace EFLM36Bulk.D001N087
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T121.g981,[9,11,10,4,5,2,3,0,6,1,7,8,12]⟩,⟨EFLM36Tree.T121.g984,[9,11,10,4,5,2,7,1,3,0,6,8,12]⟩,⟨EFLM36Tree.T121.g984,[9,11,10,4,5,2,7,1,0,6,3,8,12]⟩,⟨EFLM36Tree.T121.g984,[11,9,10,4,5,7,2,1,3,0,6,8,12]⟩,⟨EFLM36Tree.T121.g984,[11,9,10,4,5,7,2,1,0,6,3,8,12]⟩,⟨EFLM36Tree.T123.g1000,[9,11,10,4,5,0,7,6,1,2,3,8,12]⟩,⟨EFLM36Tree.T123.g999,[9,11,10,4,5,0,6,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T123.g999,[9,11,10,4,5,0,6,2,1,7,3,8,12]⟩,⟨EFLM36Tree.T123.g999,[9,11,10,4,5,0,6,1,7,2,3,8,12]⟩,⟨EFLM36Tree.T115.g933,[11,9,10,5,6,3,4,0,1,2,8,7,12]⟩,⟨EFLM36Tree.T115.g933,[11,9,10,5,6,3,4,0,2,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1025,[11,9,10,4,5,6,3,2,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g933,[11,9,10,5,6,3,4,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1025,[11,9,10,4,5,6,3,1,7,2,0,8,12]⟩,⟨EFLM36Tree.T127.g1026,[11,9,10,4,5,7,3,1,6,2,0,8,12]⟩,⟨EFLM36Tree.T115.g933,[9,11,10,5,6,4,3,0,1,2,8,7,12]⟩,⟨EFLM36Tree.T115.g933,[9,11,10,5,6,4,3,0,2,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1025,[9,11,10,4,5,3,6,2,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g933,[9,11,10,5,6,4,3,2,0,1,8,7,12]⟩,⟨EFLM36Tree.T127.g1025,[9,11,10,4,5,3,6,1,7,2,0,8,12]⟩,⟨EFLM36Tree.T127.g1026,[9,11,10,4,5,3,7,1,6,2,0,8,12]⟩,⟨EFLM36Tree.T116.g943,[9,11,10,4,5,3,6,1,2,7,8,0,12]⟩,⟨EFLM36Tree.T125.g1010,[9,11,10,3,4,2,5,1,7,0,6,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false]] 11 [16,11,11,10,9,8,8,8,8,8,0] [4,0,0,1,1,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N087

namespace EFLM36Bulk.D001N088
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T115.g934,[9,11,10,4,5,6,0,2,3,1,7,8,12]⟩,⟨EFLM36Tree.T115.g934,[9,11,10,4,5,6,0,2,1,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1024,[9,11,10,3,4,5,6,2,1,7,0,8,12]⟩,⟨EFLM36Tree.T115.g934,[9,11,10,4,5,6,0,1,2,3,7,8,12]⟩,⟨EFLM36Tree.T126.g1024,[9,11,10,3,4,5,6,1,7,2,0,8,12]⟩,⟨EFLM36Tree.T126.g1024,[9,11,10,3,4,5,1,7,6,2,0,8,12]⟩]
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false]] 11 [16,11,11,11,8,8,8,8,8,8,0] [4,0,0,0,2,2,2,2,2,2,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D001N088

namespace EFLM36Bulk.D001N089
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [17,10,10,10,9,9,8,8,8,8,0] [3,1,1,1,1,1,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false],[false,false,false,true,false,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N090.done,EFLM36Bulk.D001N095.done,EFLM36Bulk.D001N105.done,EFLM36Bulk.D001N106.done,EFLM36Bulk.D001N116.done,EFLM36Bulk.D001N117.done,EFLM36Bulk.D001N118.done,EFLM36Bulk.D001N119.done,EFLM36Bulk.D001N120.done,True.intro⟩
end EFLM36Bulk.D001N089

namespace EFLM36Bulk.D001N121
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [17,11,10,10,9,8,8,8,8,8,0] [3,0,1,1,1,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N122.done,EFLM36Bulk.D001N128.done,EFLM36Bulk.D001N129.done,EFLM36Bulk.D001N130.done,EFLM36Bulk.D001N131.done,EFLM36Bulk.D001N132.done,True.intro⟩
end EFLM36Bulk.D001N121
