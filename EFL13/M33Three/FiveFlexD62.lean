module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D62
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 97, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 247330401473104534060502521025890687135763377926692124296676969986392637712115055417567636152139233936382884285297176683871859997347922337440904833509814254251848137768435712 (fun i => if i.val = 0 then {(0,1), (5,5), (3,6)} else if i.val = 1 then {(1,1), (0,2), (6,3)} else if i.val = 2 then {(2,2), (0,4), (4,6)} else {(0,3), (1,4), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D62
