module
public import EFL13.M34.SpokeNF
public import EFL13.R6.Invariantie
@[expose] public section

namespace EFLM34NF
open Finset EFL13Geometry LL EFLM34Overlap EFL13RankSixCatalogue EFL13R6Inv
abbrev Point := Fin 13

def residual (G : Family) (a : Point) := G.filter (a ∉ ·)
def restore (D : Family) (a : Point) : Family :=
  D ∪ (((univ.erase a).filter (fun x => (thru D x).card % 2 = 1)).image (fun x => {a,x}))

private theorem pair_ident {L : EFL13Geometry.Line} {a x : Point} (ne : a ≠ x)
    (sz : L.card = 2) (ha : a ∈ L) (hx : x ∈ L) : ({a,x} : EFL13Geometry.Line) = L := by
  apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hx⟩)
  rw [sz,card_pair ne]

private theorem residual_odd (G : Family) (rank : ∀ L ∈ G, L.card = 2)
    (even : ∀ x, (thru G x).card % 2 = 0) {a x : Point} (ne : a ≠ x) :
    (thru (residual G a) x).card % 2 = 1 ↔ ({a,x} : EFL13Geometry.Line) ∈ G := by
  have split : thru G x = thru (residual G a) x ∪
      (if ({a,x} : EFL13Geometry.Line) ∈ G then {{a,x}} else ∅) := by
    ext L
    by_cases edge : ({a,x} : EFL13Geometry.Line) ∈ G
    · simp only [edge,ite_true,mem_union,mem_singleton,mem_thru,residual,mem_filter]
      constructor
      · rintro ⟨l,xl⟩
        by_cases al : a ∈ L
        · exact .inr (pair_ident ne (rank L l) al xl).symm
        · exact .inl ⟨⟨l,al⟩,xl⟩
      · rintro (⟨⟨l,_⟩,xl⟩ | rfl)
        · exact ⟨l,xl⟩
        · exact ⟨edge,by simp⟩
    · simp only [edge,ite_false,union_empty,mem_thru,residual,mem_filter]
      constructor
      · rintro ⟨l,xl⟩
        exact ⟨⟨l,fun al => edge ((pair_ident ne (rank L l) al xl).symm ▸ l)⟩,xl⟩
      · rintro ⟨⟨l,_⟩,xl⟩; exact ⟨l,xl⟩
  have ev := even x
  by_cases edge : ({a,x} : EFL13Geometry.Line) ∈ G
  · have notin : ({a,x} : EFL13Geometry.Line) ∉ thru (residual G a) x := by simp [thru,residual]
    simp only [edge,ite_true] at split
    rw [split,union_singleton,card_insert_of_notMem notin] at ev
    exact ⟨fun _ => edge,fun _ => by omega⟩
  · simp only [edge,ite_false,union_empty] at split
    rw [split] at ev
    simp [edge,ev]

theorem restored (G : Family) (rank : ∀ L ∈ G, L.card = 2)
    (even : ∀ x, (thru G x).card % 2 = 0) (a : Point) : restore (residual G a) a = G := by
  ext L
  constructor
  · intro l
    rcases mem_union.mp l with l | l
    · exact (mem_filter.mp l).1
    obtain ⟨x,hx,rfl⟩ := mem_image.mp l
    obtain ⟨xa,odd⟩ := mem_filter.mp hx
    exact (residual_odd G rank even (mem_erase.mp xa).1.symm).mp odd
  · intro l
    by_cases al : a ∈ L
    · have large : 0 < (L.erase a).card := by rw [card_erase_of_mem al,rank L l]; decide
      obtain ⟨x,xe⟩ := card_pos.mp large
      obtain ⟨xa,xl⟩ := mem_erase.mp xe
      have eq := pair_ident xa.symm (rank L l) al xl
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨xa,mem_univ _⟩,
        (residual_odd G rank even xa.symm).mpr (eq.symm ▸ l)⟩,eq⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨l,al⟩)

theorem residual_count (G : Family) (a : Point) (twelve : G.card = 12) (six : (thru G a).card = 6) :
    (residual G a).card = 6 := by
  have eq := card_filter_add_card_filter_not (s := G) (fun L => a ∈ L)
  change (thru G a).card + (residual G a).card = G.card at eq
  omega

theorem residual_perm (p : Equiv.Perm Point) (G : Family) (a : Point) :
    residual (permFamily p G) (p a) = permFamily p (residual G a) := by
  ext M
  constructor
  · intro h
    obtain ⟨m,abs⟩ := mem_filter.mp h
    obtain ⟨N,n,rfl⟩ := perm_cases p G m
    exact mem_image.mpr ⟨N,mem_filter.mpr ⟨n,fun incl => abs ((mem_pmap p).mpr incl)⟩,rfl⟩
  · intro h
    obtain ⟨N,n,rfl⟩ := mem_image.mp h
    obtain ⟨n,abs⟩ := mem_filter.mp n
    exact mem_filter.mpr ⟨(mem_perm p G).mpr n,fun incl => abs ((mem_pmap p).mp incl)⟩

theorem thru_perm (p : Equiv.Perm Point) (G : Family) (a : Point) :
    (thru (permFamily p G) (p a)).card = (thru G a).card :=
  card_thru p _ _ (fun _ n => (perm_cases p G n).imp (fun _ h => h.2)) (fun _ => mem_perm p G) a

end EFLM34NF
