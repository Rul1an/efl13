module
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.D64
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def input : List Nat := [7, 25, 224, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]
def tags : Pages := []

theorem p0 : TwinPage (sys input) 3 tags 0 := by
  apply twinPage 7 117573199455776218486748409633639350508533562782924783069601973214791688791597207878723895029556840380760443316175046292453956120342711463014946210827581409998811754282571797242592593313633650478556381184 (fun i => if i.val = 0 then {(0,4), (1,5), (2,6)} else if i.val = 1 then {(0,3), (2,4), (3,5)} else if i.val = 2 then {(6,3), (7,4), (0,5)} else {(4,4), (5,5), (1,6)})
  · refine ⟨?_,?_,?_,?_,by simp,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold twinCheck
    decide +kernel
  · unfold rowOK
    decide +kernel

theorem result : Twins (sys input) 3 ∅ := noHeavy p0
end EFL13M33Three.Vacancy.Flex.D64
