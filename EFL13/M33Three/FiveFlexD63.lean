module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D63
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 98, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 3121748550316014412743117030166142747082000022389862134600981013245021244543572501079853392591116881895760711105125235944721886670209429111046144 (fun i => if i.val = 0 then {(0,2), (1,3), (2,6)} else if i.val = 1 then {(1,2), (0,3), (2,5)} else if i.val = 2 then {(1,4), (5,5), (0,6)} else {(3,4), (6,5), (4,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D63
