module
public import EFL13.M36Bulk.H10B030
public import EFL13.M36Bulk.H10B031
public import EFL13.M36Bulk.H10B032
public import EFL13.M36Bulk.H10B033
public import EFL13.M36Bulk.H10B034
public import EFL13.M36Bulk.H10B035
public import EFL13.M36Bulk.H10B036
public import EFL13.M36Bulk.H10B037
public import EFL13.M36Bulk.H10B038
public import EFL13.M36Bulk.H10B039
public import EFL13.M36Census.Batch
public import EFL13.M36Tree.T032
public import EFL13.M36Tree.T035
public import EFL13.M36Tree.T037
public import EFL13.M36Tree.T039
public import EFL13.M36Tree.T040
public import EFL13.M36Tree.T042
public import EFL13.M36Tree.T043
public import EFL13.M36Tree.T045
public import EFL13.M36Tree.T046
public import EFL13.M36Tree.T047
public import EFL13.M36Tree.T048
public import EFL13.M36Tree.T050
@[expose] public section

namespace EFLM36Bulk.D003N117
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false]] 11 [19,17,16,10,10,9,8,8,0,0,0] [2,3,4,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N118.done,EFLM36Bulk.D003N119.done,EFLM36Bulk.D003N120.done,EFLM36Bulk.D003N121.done,EFLM36Bulk.D003N122.done,EFLM36Bulk.D003N123.done,EFLM36Bulk.D003N138.done,EFLM36Bulk.D003N139.done,EFLM36Bulk.D003N140.done,EFLM36Bulk.D003N141.done,EFLM36Bulk.D003N142.done,EFLM36Bulk.D003N143.done,True.intro⟩
end EFLM36Bulk.D003N117

namespace EFLM36Bulk.D003N152
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false]] 11 [19,17,16,11,10,8,8,8,0,0,0] [2,3,4,0,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N153.done,EFLM36Bulk.D003N154.done,EFLM36Bulk.D003N155.done,EFLM36Bulk.D003N156.done,EFLM36Bulk.D003N157.done,EFLM36Bulk.D003N158.done,EFLM36Bulk.D003N159.done,True.intro⟩
end EFLM36Bulk.D003N152

namespace EFLM36Bulk.D003N160
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] 11 [19,17,17,10,10,8,8,8,0,0,0] [2,3,3,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N161.done,EFLM36Bulk.D003N162.done,EFLM36Bulk.D003N163.done,EFLM36Bulk.D003N164.done,EFLM36Bulk.D003N173.done,EFLM36Bulk.D003N174.done,True.intro⟩
end EFLM36Bulk.D003N160

namespace EFLM36Bulk.D003N176
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,false,true,true,true,false,false,false,false]] 11 [18,18,16,10,9,9,9,8,0,0,0] [3,3,4,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,false,true,true,false,false,true,false,false,false],[false,false,true,true,true,false,false,false,false,false],[false,true,false,true,false,false,true,false,false,false],[false,true,false,true,true,false,false,false,false,false],[false,true,true,false,false,false,true,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,true,false,false,true,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,false,true,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N177.done,EFLM36Bulk.D003N178.done,EFLM36Bulk.D003N179.done,EFLM36Bulk.D003N180.done,EFLM36Bulk.D003N181.done,EFLM36Bulk.D003N182.done,EFLM36Bulk.D003N183.done,EFLM36Bulk.D003N184.done,EFLM36Bulk.D003N185.done,EFLM36Bulk.D003N186.done,EFLM36Bulk.D003N187.done,EFLM36Bulk.D003N188.done,EFLM36Bulk.D003N189.done,EFLM36Bulk.D003N190.done,EFLM36Bulk.D003N191.done,True.intro⟩
end EFLM36Bulk.D003N176

namespace EFLM36Bulk.D003N192
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def witnesses : List Witness := [⟨EFLM36Tree.T040.g331,[9,7,0,1,8,4,2,3,5,6,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[9,7,6,5,8,4,1,3,0,2,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[9,7,6,5,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T039.g322,[9,7,5,6,8,4,1,3,0,2,10,11,12]⟩,⟨EFLM36Tree.T037.g305,[9,7,5,6,8,4,0,2,1,3,10,11,12]⟩,⟨EFLM36Tree.T037.g310,[9,7,5,6,8,4,0,1,2,3,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[9,6,7,0,8,3,1,2,5,4,10,11,12]⟩,⟨EFLM36Tree.T035.g287,[9,7,6,0,8,4,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T032.g270,[9,6,7,0,8,3,1,2,4,5,10,11,12]⟩,⟨EFLM36Tree.T032.g267,[9,6,0,7,8,3,1,2,5,4,10,11,12]⟩,⟨EFLM36Tree.T032.g270,[9,6,0,7,8,3,1,2,5,4,10,11,12]⟩,⟨EFLM36Tree.T047.g384,[9,7,6,0,8,3,1,5,2,4,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[0,8,9,7,6,4,3,1,5,2,10,11,12]⟩,⟨EFLM36Tree.T042.g348,[0,8,7,9,6,4,3,1,2,5,10,11,12]⟩,⟨EFLM36Tree.T043.g357,[0,8,7,9,6,4,2,3,1,5,10,11,12]⟩,⟨EFLM36Tree.T045.g372,[9,7,0,4,8,3,2,1,6,5,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[9,7,0,6,8,3,2,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[1,8,9,7,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T035.g287,[9,7,0,6,8,4,5,3,1,2,10,11,12]⟩,⟨EFLM36Tree.T048.g397,[9,7,6,0,8,3,2,1,4,5,10,11,12]⟩,⟨EFLM36Tree.T050.g407,[1,8,7,9,0,5,3,4,2,6,10,11,12]⟩,⟨EFLM36Tree.T046.g379,[9,7,6,0,8,3,2,4,1,5,10,11,12]⟩]
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false]] 11 [18,18,16,11,9,9,8,8,0,0,0] [3,3,4,0,1,1,2,2,0,0,0] := by
  apply node_leaf _ _ _ _ witnesses <;> decide +kernel
end EFLM36Bulk.D003N192

namespace EFLM36Bulk.D003N193
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false]] 11 [18,18,17,10,9,9,8,8,0,0,0] [3,3,3,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,false,true,false,false,true,true,false,false,false],[false,false,true,true,false,true,false,false,false,false],[false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false],[false,true,false,true,false,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false],[false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,false,true,false,false,true,false,false,false,false],[true,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N194.done,EFLM36Bulk.D003N195.done,EFLM36Bulk.D003N196.done,EFLM36Bulk.D003N197.done,EFLM36Bulk.D003N198.done,EFLM36Bulk.D003N199.done,EFLM36Bulk.D003N200.done,EFLM36Bulk.D003N201.done,EFLM36Bulk.D003N202.done,EFLM36Bulk.D003N203.done,EFLM36Bulk.D003N204.done,EFLM36Bulk.D003N205.done,EFLM36Bulk.D003N206.done,EFLM36Bulk.D003N207.done,EFLM36Bulk.D003N208.done,EFLM36Bulk.D003N209.done,EFLM36Bulk.D003N221.done,EFLM36Bulk.D003N222.done,True.intro⟩
end EFLM36Bulk.D003N193

namespace EFLM36Bulk.D003N223
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false]] 11 [18,18,17,11,9,8,8,8,0,0,0] [3,3,3,0,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false],[false,false,false,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false],[false,true,false,true,true,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N224.done,EFLM36Bulk.D003N225.done,EFLM36Bulk.D003N226.done,EFLM36Bulk.D003N227.done,EFLM36Bulk.D003N228.done,EFLM36Bulk.D003N229.done,EFLM36Bulk.D003N230.done,EFLM36Bulk.D003N231.done,True.intro⟩
end EFLM36Bulk.D003N223

namespace EFLM36Bulk.D003N232
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false]] 11 [19,18,16,10,9,9,8,8,0,0,0] [2,3,4,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,false,false,false],[false,false,false,true,false,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,false,true,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,false,true,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N233.done,EFLM36Bulk.D003N234.done,EFLM36Bulk.D003N235.done,EFLM36Bulk.D003N236.done,EFLM36Bulk.D003N237.done,EFLM36Bulk.D003N238.done,EFLM36Bulk.D003N253.done,EFLM36Bulk.D003N254.done,EFLM36Bulk.D003N255.done,EFLM36Bulk.D003N256.done,EFLM36Bulk.D003N257.done,EFLM36Bulk.D003N258.done,True.intro⟩
end EFLM36Bulk.D003N232

namespace EFLM36Bulk.D003N267
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false]] 11 [19,18,16,11,9,8,8,8,0,0,0] [2,3,4,0,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N268.done,EFLM36Bulk.D003N269.done,EFLM36Bulk.D003N270.done,EFLM36Bulk.D003N271.done,EFLM36Bulk.D003N272.done,EFLM36Bulk.D003N273.done,EFLM36Bulk.D003N274.done,True.intro⟩
end EFLM36Bulk.D003N267

namespace EFLM36Bulk.D003N275
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false]] 11 [19,18,17,10,9,8,8,8,0,0,0] [2,3,3,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N276.done,EFLM36Bulk.D003N291.done,EFLM36Bulk.D003N292.done,EFLM36Bulk.D003N293.done,EFLM36Bulk.D003N294.done,EFLM36Bulk.D003N309.done,EFLM36Bulk.D003N310.done,EFLM36Bulk.D003N311.done,EFLM36Bulk.D003N323.done,EFLM36Bulk.D003N324.done,EFLM36Bulk.D003N325.done,True.intro⟩
end EFLM36Bulk.D003N275

namespace EFLM36Bulk.D003N333
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false]] 11 [19,18,17,11,8,8,8,8,0,0,0] [2,3,3,0,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N334.done,EFLM36Bulk.D003N335.done,EFLM36Bulk.D003N336.done,EFLM36Bulk.D003N337.done,True.intro⟩
end EFLM36Bulk.D003N333

namespace EFLM36Bulk.D003N338
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false]] 11 [19,19,16,10,9,8,8,8,0,0,0] [2,2,4,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,false,false,false,false],[false,false,false,true,true,false,false,false,false,false],[false,false,true,false,true,false,false,false,false,false],[false,false,true,true,false,false,false,false,false,false],[false,true,false,false,true,false,false,false,false,false],[false,true,false,true,false,false,false,false,false,false],[false,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,false,false,false,false,false],[true,false,false,true,false,false,false,false,false,false],[true,false,true,false,false,false,false,false,false,false],[true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N339.done,EFLM36Bulk.D003N340.done,EFLM36Bulk.D003N341.done,EFLM36Bulk.D003N342.done,EFLM36Bulk.D003N343.done,EFLM36Bulk.D003N355.done,EFLM36Bulk.D003N356.done,EFLM36Bulk.D003N357.done,EFLM36Bulk.D003N358.done,EFLM36Bulk.D003N359.done,EFLM36Bulk.D003N360.done,True.intro⟩
end EFLM36Bulk.D003N338
