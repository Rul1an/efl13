module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D60
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 98, 168, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 157122749179014809760688558841607824318220403932455722531382923333723061042886869726233987180788686775290600013626784703173820963624317705528625808277504 (fun i => if i.val = 0 then {(0,3), (1,4), (2,5)} else if i.val = 1 then {(1,3), (0,4), (3,5)} else if i.val = 2 then {(4,3), (3,4), (1,6)} else {(5,4), (0,5), (2,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D60
