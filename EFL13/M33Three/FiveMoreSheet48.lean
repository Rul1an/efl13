module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet48 : Equipped (sys F67.input) tags gates 48 := by
  apply equipped 7 494660802946209068121005042051781374271526667127952052091095703815290653733261352264231499170621655241416479772616776692768160988066804524353822218948223363206178752715292672 [7, 40, 80] (fun i => if i.val = 0 then {(4, 1),(0, 2),(2, 4)} else if i.val = 1 then {(6, 1),(1, 2),(2, 3)} else {(1, 3),(0, 4),(3, 5)})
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

theorem sheet49 : Equipped (sys F67.input) tags gates 49 := by
  apply equipped 7 6243497100632051006835853856238672667150365461451194679622441319916587142086012826686038983313050701561969921757077665253098664221732191378341888 [7, 48, 136] (fun i => if i.val = 0 then {(4, 1),(0, 2),(3, 4)} else if i.val = 1 then {(5, 1),(1, 2),(2, 5)} else {(7, 4),(0, 5),(2, 6)})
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

theorem sheet50 : Equipped (sys F67.input) tags gates 50 := by
  apply equipped 7 6243497100631984462766500239993370573487419774663031589143915015344211731131846438591668222401784829707973803124459737986716778095444876922454016 [7, 40, 192] (fun i => if i.val = 0 then {(6, 1),(3, 3),(2, 4)} else if i.val = 1 then {(7, 1),(5, 3),(1, 5)} else {(1, 4),(0, 5),(2, 6)})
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

theorem sheet51 : Equipped (sys F67.input) tags gates 51 := by
  apply equipped 7 989321605892418136242010084078588760140525396404849343799121836440970749800684135232338669451914141319279787958005807471633230903220147802081553261348504802290246682534739968 [7, 96, 144] (fun i => if i.val = 0 then {(4, 1),(5, 2),(1, 5)} else if i.val = 1 then {(7, 1),(0, 4),(1, 6)} else {(6, 2),(2, 4),(0, 6)})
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

theorem sheet52 : Equipped (sys F67.input) tags gates 52 := by
  apply equipped 7 494660802946209068121005042051781374271526667127950068925395845416491888823224880196721050976130047380790083992877179277014709063975935550970183171003674466844546382407139328 [7, 48, 136] (fun i => if i.val = 0 then {(4, 1),(3, 3),(2, 6)} else if i.val = 1 then {(5, 1),(0, 4),(1, 5)} else {(7, 3),(1, 4),(2, 5)})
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

theorem sheet53 : Equipped (sys F67.input) tags gates 53 := by
  apply equipped 7 247330401473104534060502521032134184236395373480136078074876179359774021764068811332918262081720911528222613532806809499044277505894181635329547175741966253946312168958853120 [7, 40, 192] (fun i => if i.val = 0 then {(6, 0),(3, 3),(2, 4)} else if i.val = 1 then {(7, 0),(5, 3),(0, 5)} else {(1, 4),(2, 5),(0, 6)})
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
theorem block48 (k : ℕ) (lo : 48 ≤ k) (hi : k < 54) : Equipped (sys F67.input) tags gates k := by
  have cases : k=48 ∨ k=49 ∨ k=50 ∨ k=51 ∨ k=52 ∨ k=53 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet48
  · exact sheet49
  · exact sheet50
  · exact sheet51
  · exact sheet52
  · exact sheet53
end EFL13M33Three.Vacancy.Flex.More
