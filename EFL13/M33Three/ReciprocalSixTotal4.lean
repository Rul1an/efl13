module
public import EFL13.M33Three.ReciprocalSixGrid4B00
public import EFL13.M33Three.ReciprocalSixGrid4B01
public import EFL13.M33Three.ReciprocalSixGrid4B02
public import EFL13.M33Three.ReciprocalSixGrid4B03
public import EFL13.M33Three.ReciprocalSixGrid4B04
public import EFL13.M33Three.ReciprocalSixGrid4B05
public import EFL13.M33Three.ReciprocalSixGrid4B06
public import EFL13.M33Three.ReciprocalSixGrid4B07
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
theorem total4 : Done base4 (order4.map (rows base4)) := by
  rw [grid4]
  exact join part4x0 (join part4x1 (join part4x2 (join part4x3 (join part4x4 (join part4x5 (join part4x6 (part4x7)))))))
end EFL13M33Three.Outside.SmallBook.Six
