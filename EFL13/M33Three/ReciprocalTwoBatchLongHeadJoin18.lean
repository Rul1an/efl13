module
public import EFL13.M33Three.ReciprocalTwoBatchLongNormalize
public import EFL13.M33Three.ReciprocalTwoBatchLongHeads18
public import EFL13.M33Three.ReciprocalTwoBatchLongFits18
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
open Finset LL NineRows OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem viaHeads
    (cover : ∀ A, Need (base Words.roots) 4 A → A ∈ wide.map base)
    (rows : ∀ H ∈ HeadMap.heads18.map base, RowBank (base Words.roots) H) :
    Bank (base Words.roots) := by
  apply normalizedBank (heads := HeadMap.heads18.map base) _ rows
  intro A h
  exact HeadMap.reduce HeadMap.all18 A (cover A h)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Pilot18.Bridge
