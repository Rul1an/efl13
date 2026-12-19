module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineNormalRows
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask_injective gen)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
namespace ShortBase

private theorem step0 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo1, Reach last l t) : ∀ r ∈ duo0, Reach last (false :: l) r := by
  intro r h
  simp only [duo0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo1 [3582863703552528, 3582863703552288, 3582863703552258, 3582863703544608, 3582863703544578, 3582863703543858, 3582863703360288, 3582863703360258, 3582863703359538, 3582863703344178, 3582863699428128, 3582863699428098, 3582863699427378, 3582863699412018, 3582863699104818, 3582863620784928, 3582863620784898, 3582863620784178, 3582863620768818, 3582863620461618, 3582863614563378, 3582862110835488, 3582862110835458, 3582862110834738, 3582862110819378, 3582862110512178, 3582862104613938, 3582861994513458, 3582833925112608, 3582833925112578, 3582833925111858, 3582833925096498, 3582833924789298, 3582833918891058, 3582833808790578, 3582831795524658] (by decide +kernel) tail

private theorem step1 {last : List PairState} {l : List Bool} (tail : ∀ t ∈ duo2, Reach last l t) : ∀ r ∈ duo1, Reach last (false :: l) r := by
  intro r h
  simp only [duo1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext duo2 [3582863703552528, 3582863703491088, 3582863703483408, 3582863701525008, 3582863701517328, 3582863701333008, 3582863654339088, 3582863654331408, 3582863654147088, 3582863650214928, 3582862647706128, 3582862647698448, 3582862647514128, 3582862643581968, 3582862564938768, 3582842515046928, 3582842515039248, 3582842514854928, 3582842510922768, 3582842432279568, 3582840922330128] (by decide +kernel) tail


def one : List PairState := [([3, 12], [5]), ([3, 12], [17]), ([3, 12], [48])]
def ends : List PairState := [([3, 12], [5, 10]), ([3, 12], [5, 18]), ([3, 12], [5, 48]), ([3, 12], [17, 34]), ([3, 12], [17, 36]), ([3, 12], [17, 96]), ([3, 12], [48, 192])]
private theorem to_one {l : List Bool}
    (tail : ∀ t ∈ one, Reach ends l t) : ∀ r ∈ duo2, Reach ends (true :: l) r := by
  intro r h
  simp only [duo2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact reachNext one [3582863703552528, 3582863703552513, 3582863703548688, 3582863703548673, 3582863703552528, 3582863703552513, 3582863703543858, 3582863703540018, 3582863702569488, 3582863702569473, 3582863702560818, 3582863702556978, 3582863703552528, 3582863671112208, 3582863671112193, 3582863671103538, 3582863671099698, 3582863687823888, 3582863685857808, 3582862916137488, 3582862916137473, 3582862916128818, 3582862916124978, 3582863184507408, 3582863182541328, 3582863135355408, 3582846810010128, 3582846810010113, 3582846810001458, 3582846809997618, 3582851104911888, 3582851102945808, 3582851055759888, 3582850049126928] (by decide +kernel) tail

private theorem to_ends {l : List Bool}
    (tail : ∀ t ∈ ends, Reach ends l t) : ∀ r ∈ one, Reach ends (true :: l) r := by
  intro r h
  simp only [one,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact reachNext ends [3582863703552528, 3582863703552528, 3582863703543858, 3582863702569488, 3582863702560818, 3582863703552528, 3582863671112208, 3582863671103538, 3582863687823888, 3582863685857808, 3582862916137488, 3582862916128818, 3582863184507408, 3582863182541328, 3582863135355408, 3582846810010128, 3582846810001458, 3582851104911888, 3582851102945808, 3582851055759888, 3582850049126928] (by decide +kernel) tail
  · exact reachNext ends [3582863703552513, 3582863703548673, 3582863703552528, 3582863703552528, 3582863703548688, 3582863687823888, 3582863687823888, 3582863687820048, 3582863703552528, 3582863184507408, 3582863184507408, 3582863184503568, 3582863451894288, 3582863420437008, 3582851104911888, 3582851104911888, 3582851104908048, 3582855398830608, 3582855367373328, 3582854612398608] (by decide +kernel) tail
  · exact reachNext ends [3582863703552528, 3582863703552513, 3582863703548688, 3582863703548673, 3582863671112208, 3582863671112193, 3582863671103538, 3582863671099698, 3582862916137488, 3582862916137473, 3582862916128818, 3582862916124978, 3582863703552528, 3582846810010128, 3582846810010113, 3582846810001458, 3582846809997618, 3582859677020688, 3582859173704208] (by decide +kernel) tail

theorem route : Reach ends [false,false,true,true] ([],[]) := by
  exact step0 (step1 (to_one (to_ends (fun _ h => reachEnd h)))) _ (by decide +kernel)

end ShortBase

theorem Order4.shortBase {F : Family} {L : Line} {d : ℕ} (T : Order4 F L) (S : Quad F L)
    (a : (T.R 1).card = 2) (b : (T.R 2).card = 2) (c : (T.R 3).card = d) :
    ∃ t ∈ ShortBase.ends, ∃ σ : Point ↪ Point, (outside L).map σ = firstNine ∧
      reprOf (T.R 1) σ t.1 ∧ reprOf (T.R 2) σ t.2 ∧
      ∃ s ∈ EFLSlots.matches d (gen (t.1 ++ t.2) 9 2 511), reprOf (T.R 3) σ s := by
  obtain ⟨τ,h⟩ := labelNine S.nine
  let R : Duo := fun i => if i then T.R 2 else T.R 1
  have rows : ∀ i, Row (outside L) (R i) := by
    intro i
    cases i
    · exact T.edge S 1
    · exact T.edge S 2
  have sizes : ∀ i, (∅ : Family).card + [false,false,true,true].count i = (R i).card := by
    intro i
    cases i
    · exact (by decide : (∅ : Family).card + [false,false,true,true].count false = 2).trans a.symm
    · exact (by decide : (∅ : Family).card + [false,false,true,true].count true = 2).trans b.symm
  have start : matchRep (outside L) (fun _ => ∅) τ ([],[]) := by
    refine ⟨h,?_⟩
    intro i
    cases i <;> simp [reprOf,view]
  have apart : Disjoint (R false) (R true) := T.apart S (by decide : (1 : Fin 4) ≠ 2)
  obtain ⟨t,mt,σ,k,r⟩ := ShortBase.route _ R _ τ rows apart (fun _ => empty_subset _) sizes start
  have lab := mask_injective (k.trans firstMask.symm)
  have both : reprOf (T.R 1 ∪ T.R 2) σ (t.1 ++ t.2) := by
    have left : reprOf (T.R 1) σ t.1 := r false
    have right : reprOf (T.R 2) σ t.2 := r true
    unfold reprOf at left right ⊢
    rw [image_union,left,right,List.toFinset_append]
  refine ⟨t,mt,σ,lab,r false,r true,NineRows.nextRow lab (T.edge S 3) c both ?_ ?_⟩
  · intro e he
    exact (mem_union.mp he).elim ((T.edge S 1).size e) ((T.edge S 2).size e)
  · exact disjoint_union_right.mpr ⟨T.apart S (by decide),T.apart S (by decide)⟩

end EFL13M33Three.QuadNine
