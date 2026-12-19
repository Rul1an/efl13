module
public import EFL13.M33Three.LastFrame
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Last
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def pool (Q : Family) (p a b : Fin 13) := helpers Q p \ {a,b}

theorem count_pool (d : Data Q) (f : Level Q) (p a b : Fin 13) (dp : degree Q p ≤ 2) :
    6 ≤ (pool Q p a b).card + 2 * degree Q p := by
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card from d.pos p)
  obtain ⟨m,pl⟩ := mem_filter.mp hl
  have n := (sizes d f).2.2.1
  have le : normal Q ∩ support Q p ⊆ (support Q p).erase p := by
    intro r hp
    have := (mem_filter.mp (mem_inter.mp hp).1).2
    exact mem_erase.mpr ⟨by grind,(mem_inter.mp hp).2⟩
  have bound := card_le_card le
  rw [card_erase_of_mem (in_support m pl pl),support_size d.lin p (d.pos p)] at bound
  have h : (helpers Q p).card + (normal Q ∩ support Q p).card = 8 :=
    (card_sdiff_add_card_inter _ _).trans n
  have rem := card_sdiff_add_card_inter (helpers Q p) ({a,b} : Line)
  have cut := card_le_card (inter_subset_right (s₁:=helpers Q p) (s₂:=({a,b} : Line)))
  have two := card_insert_le a ({b} : Line)
  rw [card_singleton] at two
  unfold pool
  omega

theorem Frame.pool_b (s : Frame Q T x y a b) (d : Data Q) (f : Level Q) :
    2 ≤ (pool Q b a b).card := by
  have eq : pool Q b a b = helpers Q b := by
    refine Subset.antisymm sdiff_subset ?_
    intro r hr
    refine mem_sdiff.mpr ⟨hr,fun h => (mem_sdiff.mp hr).2 (in_support s.ht s.bt ?_)⟩
    rw [mem_insert,mem_singleton] at h
    exact h.elim (fun e => e.symm ▸ s.atT) (fun e => e.symm ▸ s.bt)
  rw [eq]
  obtain ⟨h,hh,ho⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Line).card < T.card by rw [card_pair s.ab,(mem_filter.mp s.ht).2]; decide)
  simp only [mem_insert,mem_singleton,not_or] at ho
  have dh := s.top h hh ho.1 ho.2
  have le : normal Q ∩ support Q b ⊆ (support Q b).erase h := by
    intro r hp
    have := (mem_filter.mp (mem_inter.mp hp).1).2
    exact mem_erase.mpr ⟨by grind,(mem_inter.mp hp).2⟩
  have bound := card_le_card le
  rw [card_erase_of_mem (in_support s.ht s.bt hh),support_size d.lin b (d.pos b),s.db] at bound
  have n := (sizes d f).2.2.1
  have := card_sdiff_add_card_inter (normal Q) (support Q b)
  unfold helpers
  omega

theorem helper (d : Data Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (hu : u ∈ pool Q p a b) : degree Q u = 3 ∧ u ≠ a ∧ u ≠ b ∧ ({p,u} : Line) ∈ pairs Q := by
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (atPt (tri Q) p).card from d.pos p)
  obtain ⟨m,pl⟩ := mem_filter.mp hl
  obtain ⟨hp,out⟩ := mem_sdiff.mp hu
  obtain ⟨du,_,pu⟩ := give d.lin cov cap m pl hp
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨du,out.1,out.2,pu⟩
end EFL13M33Three.Outside.Regular.Last
