module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineNormal
@[expose] public section
namespace EFL13M33Three.QuadNine.TwoBases
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def walk : List Bool := [false,false,false,false,true,true]
def ends : List PairState := [([3, 12, 48, 192], [5, 10]), ([3, 12, 48, 192], [5, 18]), ([3, 12, 48, 192], [18, 72]), ([3, 12, 48, 192], [18, 288]), ([3, 12, 48, 192], [5, 288])]
theorem step5 (tail : ∀ t ∈ ends, Reach ends l t) : ∀ r ∈ duo5, Reach ends (true :: l) r := by
  intro r h
  simp only [duo5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact reachNext ends [3582863703552528, 3582863703552528, 3582863703543858, 3582863702569488, 3582863702560818, 3582863135355408, 3582863135346738, 3582863700349953, 3582863701332993, 3582862883697168, 3582862883688498, 3582863448691713, 3582863449674753, 3582863701311828, 3582863701332993, 3582863702569488, 3582863703552528, 3582862883697168, 3582863135355408] (by decide +kernel) tail
  · exact reachNext ends [3582863701311813, 3582863701315653, 3582863698113093, 3582863701315653, 3582863701311813, 3582863699096133, 3582863700332613, 3582863700328773, 3582861742846533, 3582862564921413, 3582862564917573, 3582862558262853, 3582862557279813, 3582861994504773, 3582862313263173, 3582862313259333, 3582862306604613, 3582862305621573] (by decide +kernel) tail
theorem step4 (tail : ∀ t ∈ duo5, Reach ends l t) : ∀ r ∈ duo4, Reach ends (true :: l) r := by
  intro r h
  simp only [duo4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo5 [3582863703552528, 3582863703552513, 3582863703548688, 3582863703548673, 3582863701333008, 3582863701332993, 3582863701315668, 3582863701311828, 3582863700349968, 3582863700349953, 3582863700332628, 3582863700328788, 3582862564938768, 3582862564938753, 3582862564921428, 3582862564917588, 3582862558262868, 3582862557279828, 3582862313280528, 3582862313280513, 3582862313263188, 3582862313259348, 3582862306604628, 3582862305621588, 3582863703552528, 3582863703552513, 3582863703543858, 3582863703540018, 3582863699104818, 3582863698121778, 3582861994513458, 3582861742855218] (by decide +kernel) tail
theorem step3 (tail : ∀ t ∈ duo4, Reach ends l t) : ∀ r ∈ duo3, Reach ends (false :: l) r := by
  intro r h
  simp only [duo3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo4 [3582863703552528, 3582859677020688, 3582859173704208] (by decide +kernel) tail
theorem step2 (tail : ∀ t ∈ duo3, Reach ends l t) : ∀ r ∈ duo2, Reach ends (false :: l) r := by
  intro r h
  simp only [duo2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo3 [3582863703552528, 3582863687823888, 3582863685857808, 3582863184507408, 3582863182541328, 3582863135355408, 3582851104911888, 3582851102945808, 3582851055759888, 3582850049126928] (by decide +kernel) tail
theorem step1 (tail : ∀ t ∈ duo2, Reach ends l t) : ∀ r ∈ duo1, Reach ends (false :: l) r := by
  intro r h
  simp only [duo1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo2 [3582863703552528, 3582863703491088, 3582863703483408, 3582863701525008, 3582863701517328, 3582863701333008, 3582863654339088, 3582863654331408, 3582863654147088, 3582863650214928, 3582862647706128, 3582862647698448, 3582862647514128, 3582862643581968, 3582862564938768, 3582842515046928, 3582842515039248, 3582842514854928, 3582842510922768, 3582842432279568, 3582840922330128] (by decide +kernel) tail
theorem step0 (tail : ∀ t ∈ duo1, Reach ends l t) : ∀ r ∈ duo0, Reach ends (false :: l) r := by
  intro r h
  simp only [duo0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo1 [3582863703552528, 3582863703552288, 3582863703552258, 3582863703544608, 3582863703544578, 3582863703543858, 3582863703360288, 3582863703360258, 3582863703359538, 3582863703344178, 3582863699428128, 3582863699428098, 3582863699427378, 3582863699412018, 3582863699104818, 3582863620784928, 3582863620784898, 3582863620784178, 3582863620768818, 3582863620461618, 3582863614563378, 3582862110835488, 3582862110835458, 3582862110834738, 3582862110819378, 3582862110512178, 3582862104613938, 3582861994513458, 3582833925112608, 3582833925112578, 3582833925111858, 3582833925096498, 3582833924789298, 3582833918891058, 3582833808790578, 3582831795524658] (by decide +kernel) tail
theorem route : Reach ends walk ([],[]) := by
  exact step0 (step1 (step2 (step3 (step4 (step5 (fun t h => reachEnd h)))))) _ (by decide +kernel)
theorem reducePair {Y : Line} {A B : Family} (size : Y.card = 9)
    (a : Row Y A) (b : Row Y B) (sa : A.card = 4) (sb : B.card = 2) (off : Disjoint A B) :
    ∃ t ∈ ends, ∃ σ : P ↪ P, Y.map σ = firstNine ∧ reprOf A σ t.1 ∧ reprOf B σ t.2 := by
  obtain ⟨τ,h⟩ := labelNine size
  let R : Duo := fun i => if i then B else A
  have rows : ∀ i, Row Y (R i) := by intro i;cases i;exact a;exact b
  have count : ∀ i, (∅ : Family).card + walk.count i = (R i).card := by
    intro i
    cases i
    · exact (by decide : (∅ : Family).card + walk.count false = 4).trans sa.symm
    · exact (by decide : (∅ : Family).card + walk.count true = 2).trans sb.symm
  have start : matchRep Y (fun _ => ∅) τ ([],[]) := by
    refine ⟨h,?_⟩
    intro i
    cases i <;> simp [reprOf,view]
  obtain ⟨t,mt,σ,k,r⟩ := route Y R (fun _ => ∅) τ rows off (fun _ => empty_subset _) count start
  exact ⟨t,mt,σ,mask_injective (k.trans firstMask.symm),r false,r true⟩
end EFL13M33Three.QuadNine.TwoBases
