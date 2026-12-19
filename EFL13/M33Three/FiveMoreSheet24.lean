module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet24 : Equipped (sys F67.input) tags gates 24 := by
  apply equipped 7 494660802946209068121005042051781374271526722581343952132254889309234402600065609494742036584635800357597561588759776463450606918496153915727426187112053300623868706940780544 [7, 96, 136] (fun i => if i.val = 0 then {(5, 0),(3, 3),(2, 4)} else if i.val = 1 then {(6, 0),(7, 3),(0, 6)} else {(0, 4),(2, 5),(1, 6)})
  · decide +kernel
  · decide +kernel
  · unfold tested
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel
  · unfold avoids
    decide +kernel
  · unfold avoids
    decide +kernel

theorem sheet25 : Equipped (sys F67.input) tags gates 25 := by
  apply equipped 7 247330401473104534060502521029012435686079381248754480523247426441875317415508640644086067562204229428241079318209741418220964702521732636203708754161704330880054646039117824 [7, 24, 192] (fun i => if i.val = 0 then {(6, 0),(0, 3),(4, 4)} else if i.val = 1 then {(7, 0),(1, 3),(0, 5)} else {(3, 4),(2, 5),(1, 6)})
  · decide +kernel
  · decide +kernel
  · unfold tested
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel
  · unfold avoids
    decide +kernel
  · unfold avoids
    decide +kernel

theorem sheet26 : Equipped (sys F67.input) tags gates 26 := by
  apply equipped 7 989321605892418136242010084078588760140525462948923323843848422785374131112830555351785421605914210806372402694428093308119139357727623422175232017425971999860476695803854848 [7, 72, 160] (fun i => if i.val = 0 then {(5, 1),(3, 3),(0, 5)} else if i.val = 1 then {(7, 1),(2, 4),(0, 6)} else {(6, 3),(1, 4),(2, 5)})
  · decide +kernel
  · decide +kernel
  · unfold tested
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel
  · unfold avoids
    decide +kernel
  · unfold avoids
    decide +kernel

theorem sheet27 : Equipped (sys F67.input) tags gates 27 := by
  apply equipped 7 55453395866236700784926373114362939071100241226635446517729326967504261375345002403017769122131805704048575355156869668928579698688 [7, 48, 192] (fun i => if i.val = 0 then {(6, 1),(4, 2),(1, 4)} else if i.val = 1 then {(7, 1),(5, 2),(0, 5)} else {(0, 4),(2, 5),(1, 6)})
  · decide +kernel
  · decide +kernel
  · unfold tested
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel
  · unfold avoids
    decide +kernel
  · unfold avoids
    decide +kernel

theorem sheet28 : Equipped (sys F67.input) tags gates 28 := by
  apply equipped 7 494660802946209068121005042058024871372158651590715907439901536452245365907534429633182365194694316194307680639856700261212362653274754521617693951092879908646317202142658560 [7, 40, 144] (fun i => if i.val = 0 then {(4, 1),(0, 2),(2, 4)} else if i.val = 1 then {(7, 1),(1, 2),(5, 5)} else {(0, 4),(3, 5),(1, 6)})
  · decide +kernel
  · decide +kernel
  · unfold tested
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel
  · unfold avoids
    decide +kernel
  · unfold avoids
    decide +kernel

theorem sheet29 : Equipped (sys F67.input) tags gates 29 := by
  apply equipped 7 247330401473104534060502521035255932786711376802192484973302863188999933599605504306341057833949396856773036192590221217824572988459962695934610982036947715924625782663544832 [7, 80, 136] (fun i => if i.val = 0 then {(0, 1),(4, 2),(1, 5)} else if i.val = 1 then {(2, 1),(6, 2),(1, 6)} else {(3, 3),(0, 5),(2, 6)})
  · decide +kernel
  · decide +kernel
  · unfold tested
    refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold slotOK
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold bonusCheck
    decide +kernel
  · unfold rowOK
    decide +kernel
  · unfold avoids
    decide +kernel
  · unfold avoids
    decide +kernel
theorem block24 (k : ℕ) (lo : 24 ≤ k) (hi : k < 30) : Equipped (sys F67.input) tags gates k := by
  have cases : k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet24
  · exact sheet25
  · exact sheet26
  · exact sheet27
  · exact sheet28
  · exact sheet29
end EFL13M33Three.Vacancy.Flex.More
