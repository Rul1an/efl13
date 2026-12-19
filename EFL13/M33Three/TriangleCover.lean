module
public import EFL13.M33Three.TriangleOptions
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TripleLow
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S : Family} {x y z : Fin 13} {c : Line → Fin 6}

structure Partial (Q A : Family) (E : Line) : Prop where
  ok : Six A
  sub : tri Q ⊆ A
  extra : ∀ L ∈ A, L ∉ tri Q → L ∈ pairs Q ∧ L ⊆ low Q 2 ∪ E
  internal : ∀ p ∈ low Q 2, ∀ q ∈ low Q 2, ({p,q} : Line) ∈ pairs Q → ({p,q} : Line) ∈ A

def Taken (Q A : Family) (x : Fin 13) := ∃ L ∈ pairs Q, L ∈ A ∧ x ∈ L

theorem start (b : Balanced Q) (sixT : Six (tri Q)) : ∃ A, Partial Q A ∅ := by
  obtain ⟨x,y,z,_,_,_,eq⟩ := card_eq_three.mp b.twos
  have dx : x ∈ low Q 2 := by rw [eq]; simp
  have dy : y ∈ low Q 2 := by rw [eq]; simp
  have dz : z ∈ low Q 2 := by rw [eq]; simp
  obtain ⟨f,w⟩ := sixT
  obtain ⟨g,good⟩ := triangle w (mem_filter.mp dx).2 (mem_filter.mp dy).2 (mem_filter.mp dz).2
  let A := tri Q ∪ (pairs Q).filter (· ⊆ low Q 2)
  refine ⟨A,⟨⟨g,paint_sub ?_ good⟩,subset_union_left,?_,?_⟩⟩
  · intro L hl
    rcases mem_union.mp hl with triL|pairL
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem triL))
    obtain ⟨lp,small⟩ := mem_filter.mp pairL
    obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp (mem_filter.mp lp).2
    have a := small (mem_insert_self _ _)
    have d := small (mem_insert_of_mem (mem_singleton_self _))
    simp only [eq,mem_insert,mem_singleton] at a d
    rcases a with rfl|rfl|rfl <;> rcases d with rfl|rfl|rfl <;>
      first | contradiction | simp [pair_comm]
  · intro L hl out
    simpa using mem_filter.mp ((mem_union.mp hl).resolve_left out)
  intro p hp q hq pq
  exact mem_union_right _ (mem_filter.mpr ⟨pq,insert_subset hp (singleton_subset_iff.mpr hq)⟩)

theorem spare_pair (b : Balanced Q) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (hx : x ∈ low Q 2) {E : Line} (small : E.card ≤ 2) :
    ∃ w, ({x,w} : Line) ∈ pairs Q ∧ degree Q w ≤ 3 ∧ w ∉ low Q 2 ∪ E := by
  have dx := (mem_filter.mp hx).2
  have size := support_size lin x (by omega)
  have xc : x ∈ support Q x := by
    obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (atPt (tri Q) x).card by change 0 < degree Q x; omega)
    exact mem_biUnion.mpr ⟨L,hl,(mem_filter.mp hl).2⟩
  let U := support Q x ∪ (low Q 2).erase x
  have bound : U.card ≤ 7 := by
    have le := card_union_le (support Q x) ((low Q 2).erase x)
    rw [card_erase_of_mem hx,b.twos] at le
    unfold U; omega
  obtain ⟨w,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (U ∪ high Q ∪ E).card < (univ : Line).card by
      have := card_union_le U (high Q)
      have := card_union_le (U ∪ high Q) E
      have := b.fours
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [U,mem_union,not_or] at out
  have wx : w ≠ x := fun e => out.1.1.1 (e.symm ▸ xc)
  have wh : ¬ 4 ≤ degree Q w := fun ge => out.1.2 (mem_filter.mpr ⟨mem_univ _,ge⟩)
  refine ⟨w,mem_filter.mpr ⟨?_,by simp [Ne.symm wx]⟩,by omega,
    fun o => (mem_union.mp o).elim (fun low => out.1.1.2 (mem_erase.mpr ⟨wx,low⟩)) out.2⟩
  apply (forced_pair lin cov (Ne.symm wx)).mpr
  rintro ⟨T,ht,xt,wt,ge⟩
  exact out.1.1.1 (mem_biUnion.mpr ⟨T,mem_filter.mpr
    ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xt⟩,wt⟩)

end EFL13M33Three.Outside.Regular.TripleLow
