module
public import EFL13.M33Three.FiveMoreCheck
public import EFL13.M33Three.FiveMoreIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem sheet30 : Equipped (sys F67.input) tags gates 30 := by
  apply equipped 7 494660802946209068121005042042416128620578701524488020372826304272221622827231156483688456429544626222189176545909611838383930328616528731939555056312243021737832137489383424 [7, 72, 160] (fun i => if i.val = 0 then {(5, 0),(3, 3),(2, 4)} else if i.val = 1 then {(7, 0),(6, 3),(0, 6)} else {(0, 4),(2, 5),(1, 6)})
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

theorem sheet31 : Equipped (sys F67.input) tags gates 31 := by
  apply equipped 7 247330401473104534060502521032134184236395384570814193180016024763110544381502160448853046033208709445538855751310486999187547180325033399975469113538247540717215065567133696 [7, 48, 192] (fun i => if i.val = 0 then {(6, 0),(4, 1),(1, 6)} else if i.val = 1 then {(7, 0),(0, 4),(1, 5)} else {(5, 1),(2, 4),(0, 6)})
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

theorem sheet32 : Equipped (sys F67.input) tags gates 32 := by
  apply equipped 7 494660802946209068121005042042416128620578701524488020375032816619219713663118782729296498802629091621335241559314716269021690747820372526178433884809240670836284293298257920 [7, 72, 144] (fun i => if i.val = 0 then {(4, 0),(3, 3),(2, 5)} else if i.val = 1 then {(7, 0),(6, 3),(0, 6)} else {(2, 4),(0, 5),(1, 6)})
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

theorem sheet33 : Equipped (sys F67.input) tags gates 33 := by
  apply equipped 7 247330401473104534060502521032134184236395373480132111265293715362733092223777436542552976584580750637705683327381226322752146866254005237151789267400919361671942858455646208 [7, 80, 136] (fun i => if i.val = 0 then {(4, 0),(3, 3),(1, 5)} else if i.val = 1 then {(6, 0),(7, 3),(0, 6)} else {(1, 4),(0, 5),(2, 6)})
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

theorem sheet34 : Equipped (sys F67.input) tags gates 34 := by
  apply equipped 7 989321605892418136242010084087954005791473373098996117694683538862416951361296336233730797113689283054285318624509842050981050795188488329442061413589243624642280554705715200 [7, 96, 144] (fun i => if i.val = 0 then {(5, 0),(4, 1),(2, 3)} else if i.val = 1 then {(6, 0),(7, 1),(0, 6)} else {(1, 3),(0, 4),(2, 6)})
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

theorem sheet35 : Equipped (sys F67.input) tags gates 35 := by
  apply equipped 7 11090680760470097105845316448266266481500253153365328904318406411289626001188115344693351274452441657019265671611657311742492409856 [7, 24, 160] (fun i => if i.val = 0 then {(0, 1),(5, 2),(1, 5)} else if i.val = 1 then {(2, 1),(7, 2),(1, 6)} else {(3, 4),(0, 5),(2, 6)})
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
theorem block30 (k : ℕ) (lo : 30 ≤ k) (hi : k < 36) : Equipped (sys F67.input) tags gates k := by
  have cases : k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sheet30
  · exact sheet31
  · exact sheet32
  · exact sheet33
  · exact sheet34
  · exact sheet35
end EFL13M33Three.Vacancy.Flex.More
