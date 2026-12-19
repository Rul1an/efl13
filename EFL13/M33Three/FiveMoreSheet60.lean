module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet60 : Equipped (sys F67.input) tags gates 60 := by
  apply equipped 7 247330401473104534060502521029012435686079347976716829616235265962997870459116664168749285197953575905095258885572986031551456019614665238273714792458833883924385453802782720 [7, 48, 192] (fun i => if i.val = 0 then {(6, 0),(4, 1),(0, 4)} else if i.val = 1 then {(7, 0),(2, 3),(1, 4)} else {(5, 1),(1, 3),(0, 6)})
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

theorem sheet61 : Equipped (sys F67.input) tags gates 61 := by
  apply equipped 7 494660802946209068121005042058024871372158662681394023516537246633884167982919791458257096477755345987401971325151702066182534848324836887582744149717637095610414930746933248 [7, 40, 144] (fun i => if i.val = 0 then {(4, 0),(0, 2),(2, 6)} else if i.val = 1 then {(7, 0),(1, 2),(2, 3)} else {(1, 3),(3, 5),(0, 6)})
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

theorem sheet62 : Equipped (sys F67.input) tags gates 62 := by
  apply equipped 7 494660802946209068121005042039294380070262764746499644502100675087873132296139292007324393646859602808518223062838424780676132717272395276731551761765931752465389352086667264 [7, 24, 96] (fun i => if i.val = 0 then {(5, 1),(0, 2),(3, 4)} else if i.val = 1 then {(6, 1),(1, 2),(2, 5)} else {(4, 4),(1, 5),(0, 6)})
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

theorem sheet63 : Equipped (sys F67.input) tags gates 63 := by
  apply equipped 7 989321605892418136242010084081710508690841455180303599121518545726500833109883247606748911319286305814853682156805264447043308730430738342918179933944315899533858527248384000 [7, 80, 160] (fun i => if i.val = 0 then {(5, 0),(4, 2),(1, 5)} else if i.val = 1 then {(7, 0),(6, 2),(0, 6)} else {(0, 4),(2, 5),(1, 6)})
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

theorem sheet64 : Equipped (sys F67.input) tags gates 64 := by
  apply equipped 7 1236652007365522670302512605098235950175656756596737976544681324010003651006840105405520806599231805694231244944730492085461464222902768363457219367727185365485245169513005056 [7, 48, 136] (fun i => if i.val = 0 then {(0, 1),(4, 2),(3, 4)} else if i.val = 1 then {(2, 1),(5, 2),(1, 6)} else {(7, 4),(1, 5),(2, 6)})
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

theorem sheet65 : Equipped (sys F67.input) tags gates 65 := by
  apply equipped 7 1236652007365522670302512605107601195826604733290882767758715020173946448217900679089968207149807995274405087725635617241528832750387179889559766958234742526876731365746802688 [7, 48, 136] (fun i => if i.val = 0 then {(4, 2),(1, 3),(2, 6)} else if i.val = 1 then {(5, 2),(2, 3),(0, 5)} else {(3, 4),(1, 5),(0, 6)})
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
theorem block60 (k : ℕ) (lo : 60 ≤ k) (hi : k < 66) : Equipped (sys F67.input) tags gates k := by
  have cases : k=60 ∨ k=61 ∨ k=62 ∨ k=63 ∨ k=64 ∨ k=65 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet60
  · exact sheet61
  · exact sheet62
  · exact sheet63
  · exact sheet64
  · exact sheet65
end EFL13M33Three.Vacancy.Flex.More
