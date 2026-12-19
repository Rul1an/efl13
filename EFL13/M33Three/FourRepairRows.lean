module
public import EFL13.M33Three.FourRepairOrder
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular
variable {Q : Family} {T : Line} {a b c x y : Fin 13}

def adj (Q : Family) (x : Fin 13) := (univ : Line).filter (fun y => x ≠ y ∧ ({x,y} : Line) ∈ Q)

theorem adj_iff : y ∈ adj Q x ↔ x ≠ y ∧ ({x,y} : Line) ∈ Q := by simp [adj]

theorem reverse_adj (h : y ∈ adj Q x) : x ∈ adj Q y :=
  adj_iff.mpr ⟨(adj_iff.mp h).1.symm,by rw [pair_comm];exact (adj_iff.mp h).2⟩

theorem excluded (lin : Linear Q) (h : y ∈ adj Q x) {L : Line}
    (l : L ∈ tri Q) (xl : x ∈ L) : y ∉ L := by
  intro yl
  obtain ⟨ne,p⟩ := adj_iff.mp h
  have two := card_pair ne
  obtain ⟨lq,three⟩ := mem_filter.mp l
  have diff : ({x,y} : Line) ≠ L := by intro e;rw [e,three] at two; contradiction
  have sub : ({x,y} : Line) ⊆ ({x,y} : Line) ∩ L := subset_inter (Subset.refl _)
    (insert_subset xl (singleton_subset_iff.mpr yl))
  have := (card_le_card sub).trans (lin _ p L lq diff)
  omega

theorem has_triple (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ne : x ≠ y) (miss : y ∉ adj Q x) : ∃ L ∈ tri Q, x ∈ L ∧ y ∈ L := by
  obtain ⟨L,h,xl,yl⟩ := cov x y ne
  have sub : ({x,y} : Line) ⊆ L := insert_subset xl (singleton_subset_iff.mpr yl)
  have diff : ({x,y} : Line) ≠ L := fun e => miss (adj_iff.mpr ⟨ne,e.symm ▸ h⟩)
  have small := card_lt_card (show ({x,y} : Line) ⊂ L from ⟨sub,fun h => diff (Subset.antisymm sub h)⟩)
  rw [card_pair ne] at small
  have := cap L h
  exact ⟨L,mem_filter.mpr ⟨h,by omega⟩,xl,yl⟩

theorem adj_size (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (x : Fin 13) : (adj Q x).card + 2 * degree Q x = 12 := by
  have eq : adj Q x = (insert x (Outside.Regular.support Q x))ᶜ := by
    ext y
    rw [mem_compl,mem_insert,not_or]
    constructor
    · intro h
      refine ⟨(adj_iff.mp h).1.symm,?_⟩
      intro hx
      obtain ⟨L,l,yl⟩ := mem_biUnion.mp hx
      exact excluded lin h (mem_filter.mp l).1 (mem_filter.mp l).2 yl
    rintro ⟨ne,no⟩
    by_contra miss
    obtain ⟨L,l,xl,yl⟩ := has_triple cov cap (Ne.symm ne) miss
    exact no (mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨l,xl⟩,yl⟩)
  rw [eq,card_compl,Fintype.card_fin]
  by_cases pos : 0 < degree Q x
  · obtain ⟨L,hl⟩ := card_pos.mp (show 0 < ((tri Q).filter (x ∈ ·)).card from pos)
    have pin : x ∈ Outside.Regular.support Q x :=
      mem_biUnion.mpr ⟨L,hl,(mem_filter.mp hl).2⟩
    have le := card_le_univ (Outside.Regular.support Q x)
    rw [insert_eq_of_mem pin,support_size lin x pos]
    rw [support_size lin x pos,Fintype.card_fin] at le
    omega
  have z : ((tri Q).filter (x ∈ ·)) = ∅ := card_eq_zero.mp (show degree Q x = 0 by omega)
  simp [Outside.Regular.support,z,degree]

theorem sparse_x (lin : Linear Q) (away3 : (away Q T).card = 3)
    (size : (adj Q a).card = 4) :
    ∃ x ∈ adj Q a, (through (away Q T) x).card ≤ 1 := by
  obtain ⟨L,M,N,lm,ln,mn,eq⟩ := card_eq_three.mp away3
  have incl (K) (h : K ∈ away Q T) := (mem_filter.mp (mem_filter.mp h).1).1
  have l := incl L (by simp [eq])
  have m := incl M (by simp [eq])
  have n := incl N (by simp [eq])
  by_contra! h
  have sub : adj Q a ⊆ (L ∩ M) ∪ (L ∩ N) ∪ (M ∩ N) := by
    intro x hx
    have hi := h x hx
    obtain ⟨U,hu,V,hv,ne⟩ := one_lt_card.mp hi
    simp only [through,mem_filter,eq,mem_insert,mem_singleton] at hu hv
    simp only [mem_union,mem_inter]
    grind
  have := card_le_card sub
  have := card_union_le (L ∩ M) (L ∩ N)
  have := card_union_le ((L ∩ M) ∪ (L ∩ N)) (M ∩ N)
  have := lin L l M m lm
  have := lin L l N n ln
  have := lin M m N n mn
  omega
end EFL13M33Three.FourRepair
