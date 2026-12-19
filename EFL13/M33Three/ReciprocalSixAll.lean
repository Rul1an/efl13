module
public import EFL13.M33Three.ReciprocalSixSpec
public import EFL13.M33Three.ReciprocalSixTotal0
public import EFL13.M33Three.ReciprocalSixTotal1
public import EFL13.M33Three.ReciprocalSixTotal2
public import EFL13.M33Three.ReciprocalSixTotal3
public import EFL13.M33Three.ReciprocalSixTotal4
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
theorem allDone : AllPlans := by
  intro p h
  simp only [plans,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact total0
  · exact total1
  · exact total2
  · exact total3
  · exact total4
end EFL13M33Three.Outside.SmallBook.Six
