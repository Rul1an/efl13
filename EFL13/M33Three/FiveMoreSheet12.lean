module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet12 : Equipped (sys F67.input) tags gates 12 := by
  apply equipped 7 1483982408838627204363015126130370134412052074623478188222726965261257394889267826671216682157844188029399245666354738536457552403727692624857707600174658703168060925400842240 [7, 40, 144] (fun i => if i.val = 0 then {(4, 0),(1, 3),(3, 5)} else if i.val = 1 then {(7, 0),(2, 3),(0, 6)} else {(0, 4),(5, 5),(1, 6)})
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

theorem sheet13 : Equipped (sys F67.input) tags gates 13 := by
  apply equipped 7 989321605892418136242010084084832257241157391958289330613597933577016001633910911485587556163940617104457448384514906332096204440378906890087896446102398201334365615076409344 [7, 80, 136] (fun i => if i.val = 0 then {(4, 0),(3, 3),(2, 6)} else if i.val = 1 then {(6, 0),(1, 4),(0, 5)} else {(7, 3),(0, 4),(2, 5)})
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

theorem sheet14 : Equipped (sys F67.input) tags gates 14 := by
  apply equipped 7 1236652007365522670302512605098235950175656767687420719042863565351817460366222613201938985025262905231436832698628926953677189800111807915469543139315792157520747892628783104 [7, 48, 72] (fun i => if i.val = 0 then {(4, 1),(0, 2),(2, 5)} else if i.val = 1 then {(5, 1),(1, 2),(2, 6)} else {(3, 3),(0, 5),(1, 6)})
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

theorem sheet15 : Equipped (sys F67.input) tags gates 15 := by
  apply equipped 7 11090682082742479655574232671449282798330119097558688760550106745565819826292948658211593294729892571285051373386295703646645518336 [7, 40, 192] (fun i => if i.val = 0 then {(6, 2),(3, 3),(0, 4)} else if i.val = 1 then {(7, 2),(5, 3),(2, 5)} else {(2, 4),(1, 5),(0, 6)})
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

theorem sheet16 : Equipped (sys F67.input) tags gates 16 := by
  apply equipped 7 1236652007365522670302512605098235950175656812050133841648495626777642699058332215546431854464552840326416061164483133203532848156883182679626775335668422568866226632587739136 [7, 80, 160] (fun i => if i.val = 0 then {(4, 0),(5, 1),(2, 3)} else if i.val = 1 then {(6, 0),(7, 1),(1, 6)} else {(0, 3),(1, 5),(2, 6)})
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

theorem sheet17 : Equipped (sys F67.input) tags gates 17 := by
  apply equipped 7 9365245650947998875502345478297048875704837691352665914274067841215083577262604246622791119969818140260975520243373930634110979589575180092964864 [7, 48, 136] (fun i => if i.val = 0 then {(4, 1),(1, 3),(7, 4)} else if i.val = 1 then {(5, 1),(2, 3),(0, 5)} else {(3, 4),(1, 5),(0, 6)})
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
theorem block12 (k : ℕ) (lo : 12 ≤ k) (hi : k < 18) : Equipped (sys F67.input) tags gates k := by
  have cases : k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet12
  · exact sheet13
  · exact sheet14
  · exact sheet15
  · exact sheet16
  · exact sheet17
end EFL13M33Three.Vacancy.Flex.More
