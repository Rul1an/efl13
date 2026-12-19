module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D56
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 42, 76, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 48, 80, 144, 96, 160, 192]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 1483982408838627204363015126121004888761104142292046519462075978580271568694070644384309713919911869936338215362085916449564342995857972295649411613932712683747452990200479744 (fun i => if i.val = 0 then {(0,1), (3,2), (2,5)} else if i.val = 1 then {(3,1), (1,2), (0,3)} else if i.val = 2 then {(1,4), (0,5), (2,6)} else {(2,4), (6,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D56
