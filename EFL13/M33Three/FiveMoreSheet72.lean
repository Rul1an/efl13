module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet72 : Equipped (sys F67.input) tags gates 72 := by
  apply equipped 7 66544075964673974562902078682083075557666693580817319151975891501423886062883953895420511049255472590528439261165403462202501890048 [7, 72, 160] (fun i => if i.val = 0 then {(5, 2),(3, 3),(1, 5)} else if i.val = 1 then {(7, 2),(6, 3),(0, 4)} else {(2, 4),(0, 5),(1, 6)})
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

theorem sheet73 : Equipped (sys F67.input) tags gates 73 := by
  apply equipped 7 741991204419313602181507563077672061407290000691928409051713259720614820338975334725678273640995528490874834173274062978008506605544700037418935634337572239734949230084620288 [7, 48, 72] (fun i => if i.val = 0 then {(4, 2),(1, 3),(2, 6)} else if i.val = 1 then {(5, 2),(2, 3),(6, 4)} else {(3, 4),(1, 5),(0, 6)})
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

theorem sheet74 : Equipped (sys F67.input) tags gates 74 := by
  apply equipped 7 989321605892418136242010084081710508690841444089622839318103384724178973115378124600924708889433770398873635963595578139583935649517507927024106000744322939956816239235432448 [7, 48, 136] (fun i => if i.val = 0 then {(4, 0),(3, 3),(1, 5)} else if i.val = 1 then {(5, 0),(7, 3),(0, 6)} else {(1, 4),(0, 5),(2, 6)})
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

theorem sheet75 : Equipped (sys F67.input) tags gates 75 := by
  apply equipped 7 9365245650948043238220755879497425727600271784283858689506479523343249377750802753358849110100569199545515295630969952112816523428023067142520832 [7, 48, 192] (fun i => if i.val = 0 then {(4, 0),(6, 1),(2, 6)} else if i.val = 1 then {(5, 0),(7, 1),(0, 5)} else {(0, 3),(2, 5),(1, 6)})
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

theorem sheet76 : Equipped (sys F67.input) tags gates 76 := by
  apply equipped 7 247330401473104534060502521022768938585447363513952973938343877573756467903889043883398956673854932563509800593499369679483596148560415026183536890593954277934319282824413184 [7, 24, 192] (fun i => if i.val = 0 then {(6, 0),(0, 3),(2, 5)} else if i.val = 1 then {(7, 0),(1, 3),(2, 6)} else {(3, 4),(0, 5),(1, 6)})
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

theorem sheet77 : Equipped (sys F67.input) tags gates 77 := by
  apply equipped 7 12486994201263991106883942063788609858010911754830773347582365243994509830453762292447794375702758110192075098301945502170450501090119702017998848 [7, 96, 136] (fun i => if i.val = 0 then {(5, 1),(3, 3),(2, 6)} else if i.val = 1 then {(6, 1),(7, 3),(0, 4)} else {(1, 4),(2, 5),(0, 6)})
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
theorem block72 (k : ℕ) (lo : 72 ≤ k) (hi : k < 78) : Equipped (sys F67.input) tags gates k := by
  have cases : k=72 ∨ k=73 ∨ k=74 ∨ k=75 ∨ k=76 ∨ k=77 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet72
  · exact sheet73
  · exact sheet74
  · exact sheet75
  · exact sheet76
  · exact sheet77
end EFL13M33Three.Vacancy.Flex.More
