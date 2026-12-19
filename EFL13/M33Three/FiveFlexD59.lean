module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D59
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 3039195973301508514535454978289430914648794649740153852719536257898562329113946943986035947421554040657098527301383452792816248204651666094699309900090283898178146187325720231936 (fun i => if i.val = 0 then {(0,2), (1,3), (2,5)} else if i.val = 1 then {(1,2), (0,3), (3,5)} else if i.val = 2 then {(3,3), (0,5), (1,6)} else {(2,4), (4,5), (5,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D59
