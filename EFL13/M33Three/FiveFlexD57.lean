module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D57
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 18730491301895964478969682469790862620774355666260146813192125486453581225414751974138057761994824938076501552130690419829164275713883874460172288 (fun i => if i.val = 0 then {(0,1), (2,2), (1,5)} else if i.val = 1 then {(1,1), (0,2), (2,5)} else if i.val = 2 then {(4,3), (3,5), (0,6)} else {(2,4), (4,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D57
