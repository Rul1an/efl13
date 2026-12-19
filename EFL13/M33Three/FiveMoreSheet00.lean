module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet0 : Equipped (sys F67.input) tags gates 0 := by
  apply equipped 7 247330401473104534060502521022768938585447363513954296045238001277815878395333392292660728239407064285970948099840633539348833747205109101099310134861785036853079931873132544 [7, 40, 192] (fun i => if i.val = 0 then {(6, 0),(3, 3),(1, 4)} else if i.val = 1 then {(7, 0),(5, 3),(0, 5)} else {(0, 4),(2, 5),(1, 6)})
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

theorem sheet1 : Equipped (sys F67.input) tags gates 1 := by
  apply equipped 7 741991204419313602181507563071428564306658027319844651493673087388925060969764253960021854515337910478358347123402244493040968581100529857718942601637056251539212977680941056 [7, 24, 96] (fun i => if i.val = 0 then {(5, 0),(1, 3),(0, 4)} else if i.val = 1 then {(6, 0),(2, 3),(0, 6)} else {(1, 4),(3, 5),(2, 6)})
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

theorem sheet2 : Equipped (sys F67.input) tags gates 2 := by
  apply equipped 7 247330401473104534060502521035255932786711376802195129194656295786826494591251776824093169462101789814909007308791307729632643076769895101274334367027052504022560575886196736 [7, 48, 72] (fun i => if i.val = 0 then {(4, 2),(3, 3),(1, 6)} else if i.val = 1 then {(5, 2),(0, 4),(2, 5)} else {(6, 3),(2, 4),(1, 5)})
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

theorem sheet3 : Equipped (sys F67.input) tags gates 3 := by
  apply equipped 7 989321605892418136242010084084832257241157380867610554293935624990789142750958672235635539179365393871744813426547245503427689384708885827024374677623051622216194215513161728 [7, 80, 136] (fun i => if i.val = 0 then {(4, 1),(3, 3),(2, 6)} else if i.val = 1 then {(6, 1),(0, 4),(1, 5)} else {(7, 3),(1, 4),(2, 5)})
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

theorem sheet4 : Equipped (sys F67.input) tags gates 4 := by
  apply equipped 7 989321605892418136242010084081710508690841399726909717518793978101370357023346798865770255034059209937456071076826658089112496291889130532478540049298703226846806297538461696 [7, 96, 144] (fun i => if i.val = 0 then {(4, 0),(5, 2),(0, 5)} else if i.val = 1 then {(7, 0),(1, 4),(0, 6)} else {(6, 2),(2, 4),(1, 6)})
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

theorem sheet5 : Equipped (sys F67.input) tags gates 5 := by
  apply equipped 7 494660802946209068121005042042416128620578756977881241409743038731900468399210831299409861459389436058654652423997300633605069791869252172101730257885052280151432579510173696 [7, 24, 160] (fun i => if i.val = 0 then {(5, 0),(0, 2),(2, 6)} else if i.val = 1 then {(7, 0),(1, 2),(2, 5)} else {(3, 4),(1, 5),(0, 6)})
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
theorem block0 (k : ℕ) (lo : 0 ≤ k) (hi : k < 6) : Equipped (sys F67.input) tags gates k := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet0
  · exact sheet1
  · exact sheet2
  · exact sheet3
  · exact sheet4
  · exact sheet5
end EFL13M33Three.Vacancy.Flex.More
