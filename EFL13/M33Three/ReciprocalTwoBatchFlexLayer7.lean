module
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C000
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C016
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C032
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C048
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C064
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C080
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C096
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C112
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C128
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C144
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C160
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C176
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C192
public import EFL13.M33Three.ReciprocalTwoBatchFlex7C208
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288

theorem joinLayer7 {A B : Layer} {i j k : ℕ}
    (a : SepPanel A i j k) (b : SepPanel B i j k) : SepPanel (A ++ B) i j k := by
  intro r h
  rcases List.mem_append.mp h with left|right
  · exact a r left
  exact b r right
theorem layer7v433 : SepPanel lev7 4 3 3 :=
  joinLayer7 portion7C000v433 (joinLayer7 portion7C016v433 (joinLayer7 portion7C032v433 (joinLayer7 portion7C048v433 (joinLayer7 portion7C064v433 (joinLayer7 portion7C080v433 (joinLayer7 portion7C096v433 (joinLayer7 portion7C112v433 (joinLayer7 portion7C128v433 (joinLayer7 portion7C144v433 (joinLayer7 portion7C160v433 (joinLayer7 portion7C176v433 (joinLayer7 portion7C192v433 (portion7C208v433)))))))))))))
theorem layer7v443 : SepPanel lev7 4 4 3 :=
  joinLayer7 portion7C000v443 (joinLayer7 portion7C016v443 (joinLayer7 portion7C032v443 (joinLayer7 portion7C048v443 (joinLayer7 portion7C064v443 (joinLayer7 portion7C080v443 (joinLayer7 portion7C096v443 (joinLayer7 portion7C112v443 (joinLayer7 portion7C128v443 (joinLayer7 portion7C144v443 (joinLayer7 portion7C160v443 (joinLayer7 portion7C176v443 (joinLayer7 portion7C192v443 (portion7C208v443)))))))))))))
end EFL13M33Three.QuadNine.Walk10
