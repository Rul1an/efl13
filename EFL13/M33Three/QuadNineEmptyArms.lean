module
public import EFL13.M33Three.QuadNineCrossEnd
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Finset Line} {L : Line}

/-- A missing pair through a hidden point gives a low colour at that point
    in every row not blocking its midpoint, unless L has that colour. -/
theorem Quad.armFree (S : Quad F L) {z : Point} {p : Lab}
    (lab : Set.InjOn p (↑(outside L) : Set Point)) {u : Shade} (H : Line → Fin 4)
    {e M : Line} (ze : z ∈ e) (two : e.card = 2) (m : M ∈ outer F L) (sub : e ⊆ M)
    (spare : middle p e ≠ u) {a : Point} (ok : a ∈ L \ blocks F L p (middle p e)) :
    middle p e ∈ freeLow F L (combined F L p u H) a z := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro hit
  rcases mem_union.mp hit with left|right
  · obtain ⟨N,n,eq⟩ := mem_image.mp left
    obtain ⟨hn,xn⟩ := mem_thru.mp n
    unfold combined at eq
    split at eq
    · exact (by decide +kernel : ∀ i j, high i ≠ low j) _ _ eq
    · have same := low_inj eq
      change _ = middle p e at same
      by_cases nl : N = L
      · simp only [nl,↓reduceIte] at same
        exact spare same.symm
      · simp only [nl,↓reduceIte] at same
        obtain ⟨ha,free⟩ := mem_sdiff.mp ok
        exact free (mem_filter.mpr ⟨ha,mem_image.mpr ⟨N \ L,hitAnchor hn nl ha xn,same⟩⟩)
  · exact S.missing lab ze two m sub right

/-- The two exterior triples give four distinct arm colours.
    At most one is the colour of the four-point line. -/
theorem Quad.threeArms (S : Quad F L) {z : Point} (hz : z ∈ hidden F L)
    (two : deg (outer F L) z = 2) {p : Lab}
    (lab : Set.InjOn p (↑(outside L) : Set Point)) (u : Shade) (H : Line → Fin 4) :
    3 ≤ (L.biUnion (fun a => freeLow F L (combined F L p u H) a z)).card := by
  let Y := (thru (outer F L) z).biUnion (fun M => M.erase z)
  have size : Y.card = 4 := by
    have dis : (↑(thru (outer F L) z) : Set Line).PairwiseDisjoint (fun M => M.erase z) := by
      intro M m N n ne
      obtain ⟨g,t⟩ := mem_thru.mp m
      obtain ⟨h,v⟩ := mem_thru.mp n
      refine disjoint_left.mpr fun y w k => ?_
      exact ne (S.g.eq (mem_filter.mp (mem_filter.mp g).1).1
        (mem_filter.mp (mem_filter.mp h).1).1 (mem_erase.mp w).1 (mem_erase.mp w).2 t
        (mem_erase.mp k).2 v)
    unfold Y
    rw [card_biUnion dis]
    calc
      _ = ∑ _M ∈ thru (outer F L) z, 2 := by
        apply sum_congr rfl
        intro M m
        obtain ⟨g,t⟩ := mem_thru.mp m
        rw [card_erase_of_mem t,(mem_filter.mp g).2]
      _ = 4 := by
        change (thru (outer F L) z).card = 2 at two
        rw [sum_const,two]
        decide
  have arm (y) (hy : y ∈ Y) : y ≠ z ∧ y ∈ outside L ∧
      ∃ M ∈ outer F L, ({z,y} : Line) ⊆ M := by
    obtain ⟨M,m,h⟩ := mem_biUnion.mp hy
    obtain ⟨g,t⟩ := mem_thru.mp m
    obtain ⟨ne,w⟩ := mem_erase.mp h
    refine ⟨ne,exteriorSub g w,M,g,?_⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  let b (y : Point) := middle p {z,y}
  have inj : Set.InjOn b (↑Y : Set Point) := by
    intro x hx y hy eq
    have v := congrArg Fin.val eq
    unfold b at v
    rw [middle_pair p (arm x hx).1.symm,middle_pair p (arm y hy).1.symm] at v
    exact lab (arm x hx).2.1 (arm y hy).2.1 (cancel9 _ _ _ v)
  let U := L.biUnion (fun a => freeLow F L (combined F L p u H) a z)
  have incl : Y.image b ⊆ insert u U := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    by_cases same : b y = u
    · exact mem_insert.mpr (.inl same)
    obtain ⟨ne,_,M,m,sub⟩ := arm y hy
    have ez : z ∈ ({z,y} : Line) := by simp
    have sz : ({z,y} : Line).card = 2 := by simp [ne.symm]
    have bound := S.band lab (b y) {z} (fun _ => {z,y})
      (by intro i hi j hj _; exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
      (by
        intro i hi
        rw [mem_singleton.mp hi]
        exact ⟨hz,ez,sub.trans (exteriorSub m),sz,rfl⟩)
    rw [card_singleton] at bound
    obtain ⟨a,ok⟩ := card_pos.mp bound
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨a,(mem_sdiff.mp ok).1,S.armFree lab H ez sz m sub same ok⟩)
  have le := (card_le_card incl).trans (card_insert_le _ _)
  rw [card_image_of_injOn inj,size] at le
  change 3 ≤ U.card
  omega

end EFL13M33Three.QuadNine
