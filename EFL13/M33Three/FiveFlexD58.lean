module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D58
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 42, 193, 33, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 11871859270709017634904121008946186870236620749089551236031275711353879981363042977818295843933738649579593128950559246789898902191138140138856459293009153175681157132451840000 (fun i => if i.val = 0 then {(0,1), (1,2), (3,4)} else if i.val = 1 then {(2,1), (0,2), (3,3)} else if i.val = 2 then {(0,3), (1,4), (5,5)} else {(0,4), (1,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D58
