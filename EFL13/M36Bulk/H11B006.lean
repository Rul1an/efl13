module
public import EFL13.M36Bulk.H10B024
public import EFL13.M36Bulk.H10B025
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T036
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T049
public import EFL13.M36Tree.T050
@[expose] public section

namespace EFLM36Bulk.D003N006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[8,7,9,0,6,3,5,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,7,0,9,6,3,5,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g291,[8,6,9,0,7,2,4,5,3,1,10,11,12]⟩]
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[true,true,false,true,false,false,false,true,false,false,false]] 11 [17,17,16,11,10,10,10,9,0,0,0] [3,3,4,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N006

namespace EFLM36Bulk.D003N007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g290,[8,6,0,9,7,1,2,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,6,9,0,7,1,2,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,6,0,9,7,1,2,5,3,4,10,11,12]⟩]
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false]] 11 [17,17,16,11,11,10,10,8,0,0,0] [3,3,4,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N007

namespace EFLM36Bulk.D003N008
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[8,9,7,0,6,3,5,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g290,[8,0,6,9,7,1,2,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,9,6,0,7,1,2,5,3,4,10,11,12]⟩,⟨EFLM36Tree.T035.g290,[8,0,9,6,7,1,2,3,4,5,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[8,6,7,9,0,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,9,0,7,6,5,3,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,9,0,6,7,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[8,6,9,7,0,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[8,6,9,0,7,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[8,9,6,7,0,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false]] 11 [17,17,17,10,10,10,10,9,0,0,0] [3,3,3,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N008

namespace EFLM36Bulk.D003N009
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g289,[8,0,7,9,6,5,3,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g291,[8,9,6,0,7,4,2,5,3,1,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,0,6,9,7,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,0,9,7,6,5,3,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g289,[8,0,9,6,7,5,1,2,3,4,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[8,9,6,7,0,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[8,9,6,0,7,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[8,6,9,7,0,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T035.g291,[8,9,0,6,7,4,5,2,3,1,10,11,12]⟩,⟨EFLM36Tree.T049.g405,[8,9,0,6,7,3,4,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[8,6,7,9,0,2,3,4,1,5,10,11,12]⟩,⟨EFLM36Tree.T049.g404,[8,6,7,0,9,2,3,4,1,5,10,11,12]⟩]
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] 11 [17,17,17,11,10,10,10,8,0,0,0] [3,3,3,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N009

namespace EFLM36Bulk.D003N011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[false,false,false,true,false,false,true,true,false,false,false]] 11 [16,16,16,11,10,10,9,9,0,0,0] [4,4,4,0,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N011

namespace EFLM36Bulk.D003N012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[false,false,false,true,true,false,true,false,false,false,false]] 11 [16,16,16,11,11,10,9,8,0,0,0] [4,4,4,0,0,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N012

namespace EFLM36Bulk.D003N013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := []
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [16,16,16,11,11,11,8,8,0,0,0] [4,4,4,0,0,0,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N013

namespace EFLM36Bulk.D003N014
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T035.g294,[8,6,9,7,5,4,0,1,3,2,10,11,12]⟩,⟨EFLM36Tree.T035.g294,[8,6,9,5,7,0,1,4,3,2,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[8,6,9,7,5,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g320,[8,6,9,5,7,4,1,3,0,2,10,11,12]⟩,⟨EFLM36Tree.T036.g296,[8,6,9,5,7,4,0,1,2,3,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false]] 11 [17,16,16,10,10,10,9,9,0,0,0] [3,4,4,1,1,1,1,1,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N014

namespace EFLM36Bulk.D003N015
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g295,[8,6,9,7,5,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[8,6,9,5,7,3,0,4,2,1,10,11,12]⟩,⟨EFLM36Tree.T035.g293,[8,6,9,7,5,3,4,0,2,1,10,11,12]⟩,⟨EFLM36Tree.T036.g295,[8,6,9,5,7,3,0,1,2,4,10,11,12]⟩,⟨EFLM36Tree.T036.g300,[8,6,9,5,7,2,1,4,3,0,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[8,6,9,7,5,3,4,1,2,0,10,11,12]⟩,⟨EFLM36Tree.T037.g303,[8,6,9,5,7,3,4,1,2,0,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false,false]] 11 [17,16,16,11,10,10,9,8,0,0,0] [3,4,4,0,1,1,1,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N015

namespace EFLM36Bulk.D003N016
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T036.g301,[8,6,9,7,5,2,3,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T036.g301,[8,6,9,5,7,2,3,1,4,0,10,11,12]⟩,⟨EFLM36Tree.T037.g308,[8,6,9,5,7,2,3,4,0,1,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [17,16,16,11,11,10,8,8,0,0,0] [3,4,4,0,0,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N016

namespace EFLM36Bulk.D003N017
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false]] 11 [17,17,16,10,10,10,9,8,0,0,0] [3,3,4,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,false,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,true,false,false,false,true,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N018.done,EFLM36Bulk.D003N019.done,EFLM36Bulk.D003N020.done,EFLM36Bulk.D003N021.done,EFLM36Bulk.D003N022.done,EFLM36Bulk.D003N023.done,EFLM36Bulk.D003N024.done,EFLM36Bulk.D003N025.done,EFLM36Bulk.D003N026.done,EFLM36Bulk.D003N027.done,EFLM36Bulk.D003N028.done,EFLM36Bulk.D003N029.done,EFLM36Bulk.D003N030.done,EFLM36Bulk.D003N031.done,EFLM36Bulk.D003N032.done,True.intro⟩
end EFLM36Bulk.D003N017

namespace EFLM36Bulk.D003N033
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g331,[7,9,0,1,8,4,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[7,9,6,5,8,4,1,3,0,2,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[7,9,6,5,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[7,9,5,6,8,4,1,3,0,2,10,11,12]⟩,⟨EFLM36Tree.T037.g305,[7,9,5,6,8,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[7,9,5,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[6,9,7,0,8,3,1,2,5,4,10,11,12]⟩,⟨EFLM36Tree.T035.g287,[7,9,6,0,8,4,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T032.g270,[6,9,7,0,8,3,1,2,4,5,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[6,9,0,7,8,3,1,2,5,4,10,11,12]⟩,⟨EFLM36Tree.T032.g270,[6,9,0,7,8,3,1,2,5,4,10,11,12]⟩,⟨EFLM36Tree.T047.g384,[7,9,6,0,8,3,1,5,2,4,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[8,0,9,7,6,4,3,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[8,0,7,9,6,4,3,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T043.g357,[8,0,7,9,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[7,9,0,4,8,3,2,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[7,9,0,6,8,3,2,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[8,1,9,7,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T035.g287,[7,9,0,6,8,4,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[7,9,6,0,8,3,2,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[8,1,7,9,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[7,9,6,0,8,3,2,4,1,5,10,11,12]⟩]
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [17,17,16,11,10,10,8,8,0,0,0] [3,3,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N033
