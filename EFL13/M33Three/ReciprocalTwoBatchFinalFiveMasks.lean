module
public import EFL13.M33Three.ReciprocalTwoBatchStepSix29
@[expose] public section

namespace EFL13M33Three.QuadNine.Step29
open Walk8 Mono39 EFL13Completion
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem residualMasks : tail6 = [[70, 176, 200, 259, 280, 292], [88, 161, 194, 276, 352, 392], [88, 164, 194, 259, 276, 296], [148, 168, 194, 268, 289, 336], [148, 168, 194, 280, 292, 321]] := by decide +kernel

theorem lastFive
    (h15 : UniversalShort [70, 176, 200, 259, 280, 292])
    (h19 : UniversalShort [88, 161, 194, 276, 352, 392])
    (h20 : UniversalShort [88, 164, 194, 259, 276, 296])
    (h30 : UniversalShort [148, 168, 194, 268, 289, 336])
    (h31 : UniversalShort [148, 168, 194, 280, 292, 321]) : MaxBank 6 tail6 := by
  have proof : ∀ t ∈ tail6, UniversalShort t := by
    intro t ht
    rw [residualMasks] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact h15
    · exact h19
    · exact h20
    · exact h30
    · exact h31
  intro t h T ls tri U valid _ _ _
  obtain ⟨c,W,work,fits,G,ready⟩ := proof t h T ls tri U valid.rows valid.sub valid.apart
  exact ofShort work fits G ready

end EFL13M33Three.QuadNine.Step29
