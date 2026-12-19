module
public import EFL13.M33Three.ReciprocalTwoBatchFlex5C000
public import EFL13.M33Three.ReciprocalTwoBatchFlex5C016
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288

theorem joinLayer5 {A B : Layer} {i j k : ℕ}
    (a : SepPanel A i j k) (b : SepPanel B i j k) : SepPanel (A ++ B) i j k := by
  intro r h
  rcases List.mem_append.mp h with left|right
  · exact a r left
  exact b r right
theorem layer5v444 : SepPanel lev5 4 4 4 :=
  joinLayer5 portion5C000v444 (portion5C016v444)
end EFL13M33Three.QuadNine.Walk10
