module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet42 : Equipped (sys F67.input) tags gates 42 := by
  apply equipped 7 989321605892418136242010084097319251442421349793140248322735574688354144701113267461650897403337228584709568913619974568405812056213928476453239085588339728247365977891667968 [7, 72, 144] (fun i => if i.val = 0 then {(4, 2),(3, 3),(1, 5)} else if i.val = 1 then {(7, 2),(6, 3),(2, 6)} else {(2, 4),(0, 5),(1, 6)})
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

theorem sheet43 : Equipped (sys F67.input) tags gates 43 := by
  apply equipped 7 247330401473104534060502521022768938585447396785991286549724242269100416692852937017740865512126378958057152790183348884737794244246983165372989297249204986311888997885935616 [7, 48, 192] (fun i => if i.val = 0 then {(6, 0),(4, 2),(0, 4)} else if i.val = 1 then {(7, 0),(5, 2),(1, 5)} else {(1, 4),(2, 5),(0, 6)})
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

theorem sheet44 : Equipped (sys F67.input) tags gates 44 := by
  apply equipped 7 494660802946209068121005042042416128620578745887201143303130896756337370228520049253363708976218793332519374791085182757255716225536590235246956406121232558494194448788881408 [7, 80, 160] (fun i => if i.val = 0 then {(5, 0),(4, 1),(0, 3)} else if i.val = 1 then {(7, 0),(6, 1),(1, 5)} else {(1, 3),(2, 5),(0, 6)})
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

theorem sheet45 : Equipped (sys F67.input) tags gates 45 := by
  apply equipped 7 741991204419313602181507563058941570105394047303638825683041175472400218161328942086158107724398072171694162161540886048408238422961708631821626934943456963698277844682539008 [7, 24, 160] (fun i => if i.val = 0 then {(5, 2),(1, 3),(0, 5)} else if i.val = 1 then {(7, 2),(2, 3),(0, 6)} else {(3, 4),(1, 5),(2, 6)})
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

theorem sheet46 : Equipped (sys F67.input) tags gates 46 := by
  apply equipped 7 989321605892418136242010084078588760140525451858241242240874786410869798482657596717821624583077149115296079841771064097759878377572579738100212130398833404873889503441321984 [7, 48, 136] (fun i => if i.val = 0 then {(4, 1),(3, 3),(0, 5)} else if i.val = 1 then {(5, 1),(7, 3),(1, 6)} else {(0, 4),(1, 5),(2, 6)})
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

theorem sheet47 : Equipped (sys F67.input) tags gates 47 := by
  apply equipped 7 247330401473104534060502521025890687135763389017370900618861006969188743264653153233906464874601120092342551268572221152782572724642435369147451431834832947295242832188538880 [7, 24, 192] (fun i => if i.val = 0 then {(6, 0),(0, 3),(1, 5)} else if i.val = 1 then {(7, 0),(4, 4),(0, 6)} else {(1, 3),(3, 4),(2, 5)})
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
theorem block42 (k : ℕ) (lo : 42 ≤ k) (hi : k < 48) : Equipped (sys F67.input) tags gates k := by
  have cases : k=42 ∨ k=43 ∨ k=44 ∨ k=45 ∨ k=46 ∨ k=47 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet42
  · exact sheet43
  · exact sheet44
  · exact sheet45
  · exact sheet46
  · exact sheet47
end EFL13M33Three.Vacancy.Flex.More
