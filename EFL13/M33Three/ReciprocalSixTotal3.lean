module
public import EFL13.M33Three.ReciprocalSixGrid3B00
public import EFL13.M33Three.ReciprocalSixGrid3B01
public import EFL13.M33Three.ReciprocalSixGrid3B02
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
theorem total3 : Done base3 (order3.map (rows base3)) := by
  rw [grid3]
  exact join part3x0 (join part3x1 (part3x2))
end EFL13M33Three.Outside.SmallBook.Six
