module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert00
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert01
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert02
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert03
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert04
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert05
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert06
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert07
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert08
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert09
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert10
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert11
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert12
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert13
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert14
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert15
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert16
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert17
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert18
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert19
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert20
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert21
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert22
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert23
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert24
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert25
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert26
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert27
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert28
public import EFL13.M33Three.ReciprocalTwoBatchMini57Cert29
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo.Small
open Stripe3.Two.Next (permutes)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
theorem supply2 : Supply 2 heads2 := by
  intro x hx
  simp only [heads2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact proved0
  · exact proved1
  · exact proved2
  · exact proved3
  · exact proved4
  · exact proved5
  · exact proved6
  · exact proved7
  · exact proved8
  · exact proved9
theorem supply3 : Supply 3 heads3 := by
  intro x hx
  simp only [heads3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact proved10
  · exact proved11
  · exact proved12
  · exact proved13
  · exact proved14
  · exact proved15
  · exact proved16
  · exact proved17
  · exact proved18
  · exact proved19
  · exact proved20
  · exact proved21
  · exact proved22
theorem supply4 : Supply 4 heads4 := by
  intro x hx
  simp only [heads4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact proved23
  · exact proved24
  · exact proved25
  · exact proved26
  · exact proved27
  · exact proved28
  · exact proved29
theorem finalCover : Cover 6 := cover57 supply2 supply3 supply4
theorem crossing57 {F : EFL13Geometry.Family} {L : LL.Line} (S : Quad F L)
    (two : (Vacancy.outer F L).card = 2)
    (crossing : Crossing F L) (num : EFL13Geometry.count F 3 = 8) :
    EFL13Completion.Colorable F := close (n:=6) S two crossing num finalCover
end EFL13M33Three.QuadNine.OddTwo.Small
