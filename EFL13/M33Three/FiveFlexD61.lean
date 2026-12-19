module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D61
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 42, 33, 65, 129, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160, 192]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 3121748550316036594098025773440290479141977173223823183352580038564141959328944309693283495883618248420680035561231583005262698964108787379601408 (fun i => if i.val = 0 then {(0,1), (3,3), (1,6)} else if i.val = 1 then {(1,1), (0,2), (2,6)} else if i.val = 2 then {(1,2), (0,3), (3,6)} else {(2,4), (5,5), (4,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D61
