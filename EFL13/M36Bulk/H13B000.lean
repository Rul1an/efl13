module
public import EFL13.M36Bulk.H12B000
public import EFL13.M36Bulk.H12B001
public import EFL13.M36Bulk.H12B002
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Bulk.D000N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [4,4,2,2,2,2,2,2,2,2,2,2,2] [4,4,2,2,2,2,2,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[false,true,true,true,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D000N001.done,EFLM36Bulk.D000N095.done,True.intro⟩
end EFLM36Bulk.D000N000

namespace EFLM36Bulk.D001N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [4,4,4,2,2,2,2,2,2,2,2,2,0] [4,4,4,2,2,2,2,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,true,true,true,false,false,false,false,false,false],[true,false,true,true,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D001N001.done,EFLM36Bulk.D001N063.done,EFLM36Bulk.D001N134.done,True.intro⟩
end EFLM36Bulk.D001N000

namespace EFLM36Bulk.D002N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [4,4,4,4,2,2,2,2,2,2,2,0,0] [4,4,4,4,2,2,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,true,false,false,false,false,false],[true,false,false,true,true,true,false,false,false,false,false,false],[true,true,false,true,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D002N001.done,EFLM36Bulk.D002N035.done,EFLM36Bulk.D002N104.done,EFLM36Bulk.D002N263.done,True.intro⟩
end EFLM36Bulk.D002N000

namespace EFLM36Bulk.D003N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [4,4,4,4,4,2,2,2,2,2,0,0,0] [4,4,4,4,4,2,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,false,true,true,true,true,false,false,false,false],[true,false,false,false,true,true,true,false,false,false,false,false],[true,true,false,false,true,true,false,false,false,false,false,false],[true,true,true,false,true,false,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D003N001.done,EFLM36Bulk.D003N010.done,EFLM36Bulk.D003N043.done,EFLM36Bulk.D003N175.done,EFLM36Bulk.D003N385.done,True.intro⟩
end EFLM36Bulk.D003N000

namespace EFLM36Bulk.D004N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [4,4,4,4,4,4,2,2,2,0,0,0,0] [4,4,4,4,4,4,2,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[true,false,false,false,false,true,true,true,false,false,false,false],[true,true,false,false,false,true,true,false,false,false,false,false],[true,true,true,false,false,true,false,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D004N001.done,EFLM36Bulk.D004N002.done,EFLM36Bulk.D004N028.done,EFLM36Bulk.D004N090.done,True.intro⟩
end EFLM36Bulk.D004N000

namespace EFLM36Bulk.D005N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [4,4,4,4,4,4,4,2,0,0,0,0,0] [4,4,4,4,4,4,4,2,0,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[true,true,true,false,false,false,true,false,false,false,false,false],[true,true,true,true,false,false,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D005N001.done,EFLM36Bulk.D005N002.done,True.intro⟩
end EFLM36Bulk.D005N000

namespace EFLM36Bulk.D006N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,2,2,2,2,2,2,2,2,2,2,2,2] [6,2,2,2,2,2,2,2,2,2,2,2,2] := by
  apply branching _ _ _ _ _ _ [[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D006N001.done,True.intro⟩
end EFLM36Bulk.D006N000

namespace EFLM36Bulk.D007N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,4,2,2,2,2,2,2,2,2,2,2,0] [6,4,2,2,2,2,2,2,2,2,2,2,0] := by
  apply branching _ _ _ _ _ _ [[false,true,true,true,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D007N001.done,EFLM36Bulk.D007N020.done,True.intro⟩
end EFLM36Bulk.D007N000

namespace EFLM36Bulk.D008N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,4,4,2,2,2,2,2,2,2,2,0,0] [6,4,4,2,2,2,2,2,2,2,2,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,true,true,true,true,true,true,false,false,false,false],[true,false,true,true,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D008N001.done,EFLM36Bulk.D008N002.done,EFLM36Bulk.D008N016.done,True.intro⟩
end EFLM36Bulk.D008N000

namespace EFLM36Bulk.D009N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,4,4,4,2,2,2,2,2,2,0,0,0] [6,4,4,4,2,2,2,2,2,2,0,0,0] := by
  apply branching _ _ _ _ _ _ [[false,false,false,true,true,true,true,true,true,false,false,false],[true,false,false,true,true,true,true,true,false,false,false,false],[true,true,false,true,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D009N001.done,EFLM36Bulk.D009N002.done,EFLM36Bulk.D009N003.done,EFLM36Bulk.D009N022.done,True.intro⟩
end EFLM36Bulk.D009N000

namespace EFLM36Bulk.D010N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,4,4,4,4,2,2,2,2,0,0,0,0] [6,4,4,4,4,2,2,2,2,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[true,true,false,false,true,true,true,true,false,false,false,false],[true,true,true,false,true,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D010N001.done,EFLM36Bulk.D010N002.done,EFLM36Bulk.D010N014.done,True.intro⟩
end EFLM36Bulk.D010N000

namespace EFLM36Bulk.D011N000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem done : Node [] 13 [6,4,4,4,4,4,2,2,0,0,0,0,0] [6,4,4,4,4,4,2,2,0,0,0,0,0] := by
  apply branching _ _ _ _ _ _ [[true,true,true,true,false,true,true,false,false,false,false,false],[true,true,true,true,true,true,false,false,false,false,false,false]] (by decide +kernel)
  exact ⟨EFLM36Bulk.D011N001.done,EFLM36Bulk.D011N002.done,True.intro⟩
end EFLM36Bulk.D011N000
