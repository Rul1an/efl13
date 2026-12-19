module
public import EFL13.M36Bulk.H11B000
public import EFL13.M36Bulk.H11B001
public import EFL13.M36Bulk.H11B002
public import EFL13.M36Bulk.H11B003
public import EFL13.M36Bulk.H11B004
public import EFL13.M36Bulk.H11B005
public import EFL13.M36Bulk.H11B006
public import EFL13.M36Bulk.H11B007
public import EFL13.M36Bulk.H11B008
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Bulk.D000N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,true,true,true,true,false,false,false,false,false,false,false]] 12 [8,5,5,5,5,4,4,4,4,4,4,4] [4,1,1,1,1,2,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,true,false,false,false],[true,false,false,false,true,true,true,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N002.done,EFLM36Bulk.D000N069.done,EFLM36Bulk.D000N087.done,EFLM36Bulk.D000N093.done,EFLM36Bulk.D000N094.done,True.intro⟩
end EFLM36Bulk.D000N001

namespace EFLM36Bulk.D000N095
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,5,5,5,4,4,4,4,4,4,4,4] [3,1,1,1,2,2,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N096.done,EFLM36Bulk.D000N125.done,EFLM36Bulk.D000N133.done,EFLM36Bulk.D000N134.done,True.intro⟩
end EFLM36Bulk.D000N095

namespace EFLM36Bulk.D001N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,true,true,true,true,false,false,false,false,false,false]] 12 [8,8,5,5,5,5,4,4,4,4,4,0] [4,4,1,1,1,1,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,true,false,false],[false,true,false,false,false,true,true,true,false,false,false],[false,true,true,false,false,true,true,false,false,false,false],[false,true,true,true,false,true,false,false,false,false,false],[false,true,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,true,false,false,false],[true,true,false,false,false,true,true,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N002.done,EFLM36Bulk.D001N012.done,EFLM36Bulk.D001N023.done,EFLM36Bulk.D001N024.done,EFLM36Bulk.D001N025.done,EFLM36Bulk.D001N026.done,EFLM36Bulk.D001N045.done,EFLM36Bulk.D001N055.done,EFLM36Bulk.D001N062.done,True.intro⟩
end EFLM36Bulk.D001N001

namespace EFLM36Bulk.D001N063
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,true,true,true,false,false,false,false,false,false,false]] 12 [9,8,5,5,5,4,4,4,4,4,4,0] [3,4,1,1,1,2,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N064.done,EFLM36Bulk.D001N077.done,EFLM36Bulk.D001N087.done,EFLM36Bulk.D001N088.done,EFLM36Bulk.D001N089.done,EFLM36Bulk.D001N121.done,EFLM36Bulk.D001N133.done,True.intro⟩
end EFLM36Bulk.D001N063

namespace EFLM36Bulk.D001N134
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,5,5,4,4,4,4,4,4,4,0] [3,3,1,1,2,2,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N135.done,EFLM36Bulk.D001N165.done,EFLM36Bulk.D001N176.done,EFLM36Bulk.D001N177.done,EFLM36Bulk.D001N197.done,EFLM36Bulk.D001N202.done,True.intro⟩
end EFLM36Bulk.D001N134

namespace EFLM36Bulk.D002N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,false,true,true,true,true,false,false,false,false,false]] 12 [8,8,8,5,5,5,5,4,4,4,0,0] [4,4,4,1,1,1,1,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,false,false,false,true,true,true,false,false],[false,false,true,true,false,false,true,true,false,false,false],[false,false,true,true,true,false,true,false,false,false,false],[false,false,true,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,true,false,false],[true,false,true,false,false,false,true,true,false,false,false],[true,false,true,true,false,false,true,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,true,false,false,false],[true,true,true,false,false,false,true,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N002.done,EFLM36Bulk.D002N003.done,EFLM36Bulk.D002N004.done,EFLM36Bulk.D002N005.done,EFLM36Bulk.D002N006.done,EFLM36Bulk.D002N007.done,EFLM36Bulk.D002N008.done,EFLM36Bulk.D002N009.done,EFLM36Bulk.D002N010.done,EFLM36Bulk.D002N022.done,EFLM36Bulk.D002N034.done,True.intro⟩
end EFLM36Bulk.D002N001

namespace EFLM36Bulk.D002N035
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,true,true,true,false,false,false,false,false,false]] 12 [9,8,8,5,5,5,4,4,4,4,0,0] [3,4,4,1,1,1,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,true,false,false,true,true,false,false,false,false],[false,false,true,true,false,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,true,false,false,true,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N036.done,EFLM36Bulk.D002N037.done,EFLM36Bulk.D002N038.done,EFLM36Bulk.D002N039.done,EFLM36Bulk.D002N040.done,EFLM36Bulk.D002N055.done,EFLM36Bulk.D002N067.done,EFLM36Bulk.D002N068.done,EFLM36Bulk.D002N097.done,True.intro⟩
end EFLM36Bulk.D002N035

namespace EFLM36Bulk.D002N104
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,true,true,false,false,false,false,false,false,false]] 12 [9,9,8,5,5,4,4,4,4,4,0,0] [3,3,4,1,1,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,false,false,false,false],[false,false,true,false,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[false,true,false,false,true,true,false,false,false,false,false],[false,true,true,false,true,false,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,true,true,false,false,false,false,false],[true,false,true,false,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,false,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N105.done,EFLM36Bulk.D002N120.done,EFLM36Bulk.D002N132.done,EFLM36Bulk.D002N133.done,EFLM36Bulk.D002N173.done,EFLM36Bulk.D002N190.done,EFLM36Bulk.D002N191.done,EFLM36Bulk.D002N214.done,EFLM36Bulk.D002N222.done,EFLM36Bulk.D002N223.done,EFLM36Bulk.D002N258.done,True.intro⟩
end EFLM36Bulk.D002N104

namespace EFLM36Bulk.D002N263
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,true,true,false,false,false,false,false,false,false,false]] 12 [9,9,9,5,4,4,4,4,4,4,0,0] [3,3,3,1,2,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,false,false,false,false],[false,false,true,true,true,false,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,false,true,true,false,false,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N264.done,EFLM36Bulk.D002N293.done,EFLM36Bulk.D002N300.done,EFLM36Bulk.D002N330.done,EFLM36Bulk.D002N335.done,EFLM36Bulk.D002N351.done,True.intro⟩
end EFLM36Bulk.D002N263

namespace EFLM36Bulk.D003N001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[false,false,false,false,true,true,true,true,false,false,false,false]] 12 [8,8,8,8,5,5,5,5,4,0,0,0] [4,4,4,4,1,1,1,1,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,false,true,false,false,false],[false,false,false,true,true,true,true,false,false,false,false],[true,false,false,true,true,false,false,true,false,false,false],[true,false,false,true,true,true,false,false,false,false,false],[true,true,false,true,false,false,false,true,false,false,false],[true,true,false,true,true,false,false,false,false,false,false],[true,true,true,false,false,false,false,true,false,false,false],[true,true,true,true,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N002.done,EFLM36Bulk.D003N003.done,EFLM36Bulk.D003N004.done,EFLM36Bulk.D003N005.done,EFLM36Bulk.D003N006.done,EFLM36Bulk.D003N007.done,EFLM36Bulk.D003N008.done,EFLM36Bulk.D003N009.done,True.intro⟩
end EFLM36Bulk.D003N001

namespace EFLM36Bulk.D003N010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,false,false,false,true,true,true,false,false,false,false,false]] 12 [9,8,8,8,5,5,5,4,4,0,0,0] [3,4,4,4,1,1,1,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,false,false,true,true,false,false,false],[false,false,false,true,true,false,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[true,false,false,false,false,false,true,true,false,false,false],[true,false,false,true,false,false,true,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,false,true,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N011.done,EFLM36Bulk.D003N012.done,EFLM36Bulk.D003N013.done,EFLM36Bulk.D003N014.done,EFLM36Bulk.D003N015.done,EFLM36Bulk.D003N016.done,EFLM36Bulk.D003N017.done,EFLM36Bulk.D003N033.done,EFLM36Bulk.D003N034.done,True.intro⟩
end EFLM36Bulk.D003N010

namespace EFLM36Bulk.D003N043
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [[true,true,false,false,true,true,false,false,false,false,false,false]] 12 [9,9,8,8,5,5,4,4,4,0,0,0] [3,3,4,4,1,1,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,false,true,true,true,false,false,false],[false,false,false,true,false,true,true,false,false,false,false],[false,false,false,true,true,true,false,false,false,false,false],[false,true,false,false,false,true,true,false,false,false,false],[false,true,false,true,false,true,false,false,false,false,false],[false,true,false,true,true,false,false,false,false,false,false],[false,true,true,false,false,true,false,false,false,false,false],[false,true,true,true,false,false,false,false,false,false,false],[true,false,false,false,false,true,true,false,false,false,false],[true,false,false,true,false,true,false,false,false,false,false],[true,false,false,true,true,false,false,false,false,false,false],[true,true,false,false,false,true,false,false,false,false,false],[true,true,false,true,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N044.done,EFLM36Bulk.D003N045.done,EFLM36Bulk.D003N046.done,EFLM36Bulk.D003N047.done,EFLM36Bulk.D003N066.done,EFLM36Bulk.D003N081.done,EFLM36Bulk.D003N082.done,EFLM36Bulk.D003N107.done,EFLM36Bulk.D003N114.done,EFLM36Bulk.D003N115.done,EFLM36Bulk.D003N116.done,EFLM36Bulk.D003N117.done,EFLM36Bulk.D003N152.done,EFLM36Bulk.D003N160.done,True.intro⟩
end EFLM36Bulk.D003N043
