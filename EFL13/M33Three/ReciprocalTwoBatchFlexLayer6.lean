module
public import EFL13.M33Three.ReciprocalTwoBatchFlex6C000
public import EFL13.M33Three.ReciprocalTwoBatchFlex6C016
public import EFL13.M33Three.ReciprocalTwoBatchFlex6C032
public import EFL13.M33Three.ReciprocalTwoBatchFlex6C048
public import EFL13.M33Three.ReciprocalTwoBatchFlex6C064
public import EFL13.M33Three.ReciprocalTwoBatchFlex6C080
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288

theorem joinLayer6 {A B : Layer} {i j k : ℕ}
    (a : SepPanel A i j k) (b : SepPanel B i j k) : SepPanel (A ++ B) i j k := by
  intro r h
  rcases List.mem_append.mp h with left|right
  · exact a r left
  exact b r right
theorem layer6v443 : SepPanel lev6 4 4 3 :=
  joinLayer6 portion6C000v443 (joinLayer6 portion6C016v443 (joinLayer6 portion6C032v443 (joinLayer6 portion6C048v443 (joinLayer6 portion6C064v443 (portion6C080v443)))))
theorem layer6v444 : SepPanel lev6 4 4 4 :=
  joinLayer6 portion6C000v444 (joinLayer6 portion6C016v444 (joinLayer6 portion6C032v444 (joinLayer6 portion6C048v444 (joinLayer6 portion6C064v444 (portion6C080v444)))))
end EFL13M33Three.QuadNine.Walk10
