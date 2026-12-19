module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet6 : Equipped (sys F67.input) tags gates 6 := by
  apply equipped 7 6243497100631984462767161613384722740240296224091011406940696233749555575220768812530154422906047015351390230727041387386174850805609384036532224 [7, 72, 144] (fun i => if i.val = 0 then {(4, 1),(3, 3),(0, 5)} else if i.val = 1 then {(7, 1),(6, 3),(1, 6)} else {(0, 4),(1, 5),(2, 6)})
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

theorem sheet7 : Equipped (sys F67.input) tags gates 7 := by
  apply equipped 7 989321605892418136242010084081710508690841444089626805646350941026064944598468745527936105466956246137425742772231640999866075919275218706913567360232173813264318473445572608 [7, 40, 80] (fun i => if i.val = 0 then {(4, 0),(3, 3),(1, 5)} else if i.val = 1 then {(6, 0),(5, 3),(0, 6)} else {(1, 4),(0, 5),(2, 6)})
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

theorem sheet8 : Equipped (sys F67.input) tags gates 8 := by
  apply equipped 7 12486994201264035469602353106768863636779623257362971273955450552970698229976469022234974262634263560143396288034621931076268848175175583859212288 [7, 48, 192] (fun i => if i.val = 0 then {(6, 1),(4, 2),(2, 6)} else if i.val = 1 then {(7, 1),(1, 4),(0, 5)} else {(5, 2),(0, 4),(2, 5)})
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

theorem sheet9 : Equipped (sys F67.input) tags gates 9 := by
  apply equipped 7 494660802946209068121005042042416128620578756977877935969138902207616233636572183835624775111249278421991818515756290692139714432823618030977474096606904810294618366282825728 [7, 96, 136] (fun i => if i.val = 0 then {(5, 0),(0, 1),(1, 2)} else if i.val = 1 then {(6, 0),(2, 1),(1, 6)} else {(0, 2),(7, 3),(2, 6)})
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

theorem sheet10 : Equipped (sys F67.input) tags gates 10 := by
  apply equipped 7 247330401473104534060502521022768938585447363513952973940550389920754558739776670129006999046939397962655865606879466136807576031601137035360992102865214598849718415880355840 [7, 24, 160] (fun i => if i.val = 0 then {(5, 0),(0, 3),(1, 5)} else if i.val = 1 then {(7, 0),(4, 4),(0, 6)} else {(1, 3),(3, 4),(2, 5)})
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

theorem sheet11 : Equipped (sys F67.input) tags gates 11 := by
  apply equipped 7 55453397849403661507523456502607768472450957265118173496823426261944968159204540896850193541752747775900082176814721430011806482432 [7, 72, 160] (fun i => if i.val = 0 then {(5, 1),(3, 3),(0, 4)} else if i.val = 1 then {(7, 1),(6, 3),(1, 6)} else {(1, 4),(0, 5),(2, 6)})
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
theorem block6 (k : ℕ) (lo : 6 ≤ k) (hi : k < 12) : Equipped (sys F67.input) tags gates k := by
  have cases : k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet6
  · exact sheet7
  · exact sheet8
  · exact sheet9
  · exact sheet10
  · exact sheet11
end EFL13M33Three.Vacancy.Flex.More
