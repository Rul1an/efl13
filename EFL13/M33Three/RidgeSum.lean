module
public import EFL13.M33Three.LastFlat
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Ridge
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

def Ceiling (Q : Family) := ∀ T ∈ tri Q, (∑ p ∈ T, degree Q p) ≤ 11

theorem neighbour_sum (lin : Linear Q) (t : count Q 3 = 13)
    (flat : Ceiling Q) (p : Fin 13) (pos : 0 < degree Q p) :
    39 + degree Q p * degree Q p ≤
      (∑ q ∈ (support Q p)ᶜ, degree Q q) + 12 * degree Q p := by
  let G := (tri Q).filter (p ∈ ·)
  have size : G.card = degree Q p := rfl
  have dis (L) (h : L ∈ G) (M) (j : M ∈ G) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have eq : (support Q p).erase p = G.biUnion (fun L => L.erase p) := by
    ext x; simp only [support,G,mem_erase,mem_biUnion,id_eq]; grind
  have le (T) (ht : T ∈ G) : degree Q p + (∑ q ∈ T.erase p, degree Q q) ≤ 11 := by
    rw [add_sum_erase _ _ (mem_filter.mp ht).2]
    exact flat T (mem_filter.mp ht).1
  obtain ⟨L,hL⟩ := card_pos.mp (show 0 < G.card by rwa [size])
  have pin : p ∈ support Q p := mem_biUnion.mpr ⟨L,hL,(mem_filter.mp hL).2⟩
  have tot := sum_add_sum_compl (support Q p) (degree Q)
  rw [sum39 Q t,← add_sum_erase _ _ pin,eq,sum_biUnion dis] at tot
  have bd := sum_le_sum le
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at bd
  omega

theorem nonneighbours (lin : Linear Q) (t : count Q 3 = 13) (p : Fin 13)
    (five : degree Q p = 5) : (∑ q ∈ (support Q p)ᶜ, degree Q q) ≤ 9 := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show (support Q p)ᶜ.card = 2 by
    rw [card_compl,Fintype.card_fin,support_size lin p (by omega),five])
  have outside {x} (hx : x ∈ (support Q p)ᶜ) : atPt (tri Q) x ⊆ tri Q \ atPt (tri Q) p := by
    intro L hl
    obtain ⟨m,xl⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr ⟨m,fun h => mem_compl.mp hx (mem_biUnion.mpr ⟨L,h,xl⟩)⟩
  have sm : (atPt (tri Q) a ∩ atPt (tri Q) b).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro L hl M hm
    obtain ⟨la,lb⟩ := mem_inter.mp hl
    obtain ⟨ma,mb⟩ := mem_inter.mp hm
    by_contra ne
    have le := lin L (mem_filter.mp (mem_filter.mp la).1).1 M
      (mem_filter.mp (mem_filter.mp ma).1).1 ne
    have sub : ({a,b} : Line) ⊆ L ∩ M := insert_subset
      (mem_inter.mpr ⟨(mem_filter.mp la).2,(mem_filter.mp ma).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp lb).2,(mem_filter.mp mb).2⟩))
    have := (card_le_card sub).trans le
    rw [card_pair ab] at this
    omega
  have le := card_le_card (union_subset (outside (show a ∈ (support Q p)ᶜ by rw [eq];simp))
    (outside (show b ∈ (support Q p)ᶜ by rw [eq];simp)))
  have rem : atPt (tri Q) p ⊆ tri Q := filter_subset _ _
  rw [card_sdiff_of_subset rem,show (tri Q).card = 13 from t,
      show (atPt (tri Q) p).card = 5 from five] at le
  have := card_union_add_card_inter (atPt (tri Q) a) (atPt (tri Q) b)
  rw [eq,sum_insert (by simp [ab]),sum_singleton]
  change (atPt (tri Q) a).card + (atPt (tri Q) b).card ≤ 9
  omega

theorem top (lin : Linear Q) (t : count Q 3 = 13) (upper : Ceiling Q) (p) : degree Q p ≤ 5 := by
  by_contra! h
  have := degree_le_six lin p
  have le := neighbour_sum lin t upper p (by omega)
  have e : degree Q p = 6 := by omega
  have empty : (support Q p)ᶜ = ∅ := card_eq_zero.mp (by
    rw [card_compl,Fintype.card_fin,support_size lin p (by omega),e])
  rw [empty,sum_empty,e] at le
  omega
end EFL13M33Three.Outside.Regular.Ridge
