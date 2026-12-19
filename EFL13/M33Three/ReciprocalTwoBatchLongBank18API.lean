module
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Store
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Words
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Rain
public import EFL13.M33Three.ReciprocalTwoBatchLongNeed18
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
open Finset LL NineRows
open Pilot18.Bridge (wide thirds coverWide coverThirds coverPrefix)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option autoImplicit false


theorem semantics : Semantics tableData Rain.ok := by
  refine ⟨Rain.lengthS,coverWide,coverThirds,coverPrefix,?_,?_,?_⟩
  · intro k i hi hit
    exact Rain.fitLong (k:=k) hi hit
  · intro k i hi hit
    exact Rain.fitShort (k:=k) hi hit
  intro k hk
  obtain ⟨y,t,v,p,u⟩ := Words.atBit (k:=k) (Rain.liveUsable hk)
  exact ⟨Words.back k,OddTwo.Small.colour (Words.ink k),0,p,y,t,v,u,fun _ h => h⟩

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
