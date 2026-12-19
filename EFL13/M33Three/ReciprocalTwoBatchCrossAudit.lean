module
public import EFL13.M33Three.ReciprocalTwoBatchOddGap
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def oldOddKeys := (List.range 10).flatMap fun i =>
  (Census.rest (8+i)).map fun o => (8+i,o)
def projectCross := (oldOddKeys.filter fun v => (!v.2.2 && v.2.1 < 7)).map
  fun v => (v.1,v.2.1)

theorem overlapAudit : oldOddKeys.Nodup ∧ oldOddKeys.length = 64 ∧
    (oldOddKeys.filter fun v => v.2.2).length = 9 ∧
    (oldOddKeys.filter fun v => 7 ≤ v.2.1).length = 10 ∧
    projectCross = junctions ∧
    (List.range 10 |>.map fun i =>
      (junctions.filter fun v => v.1 == (17-i)).length) = [3,4,4,4,5,5,5,5,5,5] := by
  decide +kernel

end EFL13M33Three.QuadNine
