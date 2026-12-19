module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet18 : Equipped (sys F67.input) tags gates 18 := by
  apply equipped 7 989321605892418136242010084087954005791473373098996117849454619201854465707128405747094414816806089113197202430046214485740591445597440429423714315016783318618374454965698560 [7, 24, 96] (fun i => if i.val = 0 then {(5, 2),(0, 3),(1, 4)} else if i.val = 1 then {(6, 2),(2, 3),(4, 5)} else {(0, 4),(3, 5),(1, 6)})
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

theorem sheet19 : Equipped (sys F67.input) tags gates 19 := by
  apply equipped 7 247330401473104534060502521025890687135763344654655794684877605565848329474219201288511304099923232975037168602206131091060739031176936717153857275438603265977401084699738112 [7, 40, 144] (fun i => if i.val = 0 then {(4, 0),(0, 1),(1, 2)} else if i.val = 1 then {(7, 0),(2, 1),(1, 6)} else {(0, 2),(5, 4),(2, 6)})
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

theorem sheet20 : Equipped (sys F67.input) tags gates 20 := by
  apply equipped 7 989321605892418136242010084078588760140525396404850665435713614184865656414365861006285769316798095322823208653392267048617961877496202339195822896614032671890592792137695232 [7, 96, 144] (fun i => if i.val = 0 then {(5, 1),(4, 2),(0, 5)} else if i.val = 1 then {(6, 1),(7, 2),(2, 6)} else {(2, 4),(1, 5),(0, 6)})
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

theorem sheet21 : Equipped (sys F67.input) tags gates 21 := by
  apply equipped 7 247330401473104534060502521025890687135763344654655794843746494549710869658128290972288862992295512358927924720301963565963346142499370725970229821600268209451182719152160768 [7, 24, 192] (fun i => if i.val = 0 then {(6, 0),(0, 3),(1, 5)} else if i.val = 1 then {(7, 0),(2, 3),(1, 6)} else {(3, 4),(0, 5),(2, 6)})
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

theorem sheet22 : Equipped (sys F67.input) tags gates 22 := by
  apply equipped 7 15608742751579983338269505621514116416074325546888133104652764517174538966946221701705170216883381632391900117545135283004379759446357043077709824 [7, 40, 80] (fun i => if i.val = 0 then {(4, 1),(0, 2),(2, 5)} else if i.val = 1 then {(6, 1),(1, 2),(2, 6)} else {(3, 3),(0, 5),(1, 6)})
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

theorem sheet23 : Equipped (sys F67.input) tags gates 23 := by
  apply equipped 7 989321605892418136242010084097319251442421349793138926377547284414297676896862099623378019570595937045130153279974578951526802319335447551322323295611121348480422780126363648 [7, 48, 72] (fun i => if i.val = 0 then {(4, 1),(1, 3),(6, 5)} else if i.val = 1 then {(5, 1),(2, 3),(0, 4)} else {(2, 4),(3, 5),(0, 6)})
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
theorem block18 (k : ℕ) (lo : 18 ≤ k) (hi : k < 24) : Equipped (sys F67.input) tags gates k := by
  have cases : k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet18
  · exact sheet19
  · exact sheet20
  · exact sheet21
  · exact sheet22
  · exact sheet23
end EFL13M33Three.Vacancy.Flex.More
