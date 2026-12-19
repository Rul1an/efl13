module
public import EFL13.M33Three.ReciprocalTwoBatchShared0Finish
public import EFL13.M33Three.ReciprocalTwoBatchShared1Finish
public import EFL13.M33Three.ReciprocalTwoBatchShared2Finish
public import EFL13.M33Three.ReciprocalTwoBatchShared3Finish
public import EFL13.M33Three.ReciprocalTwoBatchShared4Finish
public import EFL13.M33Three.ReciprocalTwoBatchShared5Finish
public import EFL13.M33Three.ReciprocalTwoBatchShared6Finish
@[expose] public section

namespace EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
theorem seven : FirstRows 4 heads4 := by
  apply FourRoute.allFour sound
  intro a h
  simp only [heads4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Shared0.covered
  · exact Shared1.covered
  · exact Shared2.covered
  · exact Shared3.covered
  · exact Shared4.covered
  · exact Shared5.covered
  · exact Shared6.covered
end EFL13M33Three.QuadNine.OddTwo.Small.Range.Fast4
