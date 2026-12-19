module
public import EFL13.M33Three.FlatCutDoor
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
def FourLow (Q : Family) := hist Q = (0,0,4,5,4)

theorem low_four (d : Data Q) (f : FourLow Q) :
    (low Q 2).card = 4 ∧ (high Q).card = 4 ∧ ∀ p, 2 ≤ degree Q p := by
  simp only [FourLow,hist,Prod.mk.injEq] at f
  refine ⟨by omega,by rw [number d.top]; omega,?_⟩
  intro p
  have := d.pos p
  by_contra! h
  have m : p ∈ low Q 1 := mem_filter.mpr ⟨mem_univ _,by omega⟩
  rw [card_eq_zero.mp f.2.1] at m
  exact notMem_empty _ m

theorem shape (d : Data Q) (f : FourLow Q) (ht : T ∈ tri Q)
    (cut : 2 ≤ (high Q ∩ T).card) :
    ∃ a ∈ T, degree Q a = 2 ∧ ∀ p ∈ T, p ≠ a → degree Q p = 4 := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (mem_filter.mp ht).2
  have le := d.flat _ ht
  rw [inter_comm,← filter_mem_eq_inter] at cut
  rw [e,sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton] at le
  have point (p) : p ∈ high Q ↔ degree Q p = 4 := by
    have := d.top p
    simp only [high,mem_filter,mem_univ,true_and]
    omega
  simp only [e,filter_insert,filter_singleton,point] at cut
  have lo := (low_four d f).2.2
  have := lo a
  have := lo b
  have := lo c
  have alt : (degree Q a = 2 ∧ degree Q b = 4 ∧ degree Q c = 4) ∨
      (degree Q b = 2 ∧ degree Q a = 4 ∧ degree Q c = 4) ∨
      (degree Q c = 2 ∧ degree Q a = 4 ∧ degree Q b = 4) := by
    split_ifs at cut <;> simp [ab,ac,bc] at cut <;> omega
  rw [e]
  simp only [mem_insert,mem_singleton]
  rcases alt with s|s|s
  · exact ⟨a,by grind⟩
  · exact ⟨b,by grind⟩
  exact ⟨c,by grind⟩

theorem extra_point (d : Data Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (f : FourLow Q) (ht : T ∈ tri Q) (xt : x ∈ T) (dx : degree Q x = 2) :
    ∃ e, degree Q e ≠ 2 ∧ ({x,e} : Line) ∈ pairs Q := by
  have n := support_size d.lin x (d.pos x)
  obtain ⟨e,_,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show (support Q x ∪ low Q 2).card < (univ : Line).card by
      rw [card_univ,Fintype.card_fin]
      have := (low_four d f).1
      exact (card_union_le _ _).trans_lt (by omega))
  have miss : e ∉ support Q x := fun h => ne (mem_union_left _ h)
  refine ⟨e,fun h => ne (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)),?_⟩
  by_contra no
  obtain ⟨L,hl,xl,el⟩ := bad_pair d.lin cov cap
    (show x ≠ e from fun eq => miss (eq ▸ in_support ht xt xt)) no
  exact miss (in_support hl xl el)
end EFL13M33Three.Outside.Regular.FlatCut
