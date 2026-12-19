module
public import EFL13.LLBasic
public import EFL13.TriplePalette
public import EFL13.M32.HubGeometry
@[expose] public section

namespace EFLM34Overlap
open Finset EFL13Geometry LL

/-- Each line through an outside point uses a different point of S when it meets S. -/
theorem meeting_bound {F T : Family} (g : Space F) (sub : T ⊆ F) {y : Fin 13}
    {S : EFL13Geometry.Line} (hy : y ∉ S) :
    ((thru T y).filter (fun M => ¬ Disjoint M S)).card ≤ S.card := by
  apply countVia _ S (fun M z => z ∈ M)
  · intro M hm
    obtain ⟨z,hM,hS⟩ := not_disjoint_iff.mp (mem_filter.mp hm).2
    exact ⟨z,hS,hM⟩
  · intro M hM N hN z hz zm zn
    obtain ⟨m,ym⟩ := mem_thru.mp (mem_filter.mp hM).1
    obtain ⟨n,yn⟩ := mem_thru.mp (mem_filter.mp hN).1
    have yz : y ≠ z := by rintro rfl; exact hy hz
    exact g.eq (sub m) (sub n) yz ym zm yn zn

/-- Select a disjoint pair of triples that can carry one common colour at the ends of a pair line. -/
theorem choose_overlap {F T : Family} (g : Space F) (sub : T ⊆ F)
    (tri : ∀ M ∈ T, M.card = 3) {x y : Fin 13} (ne : x ≠ y)
    (edge : ({x,y} : EFL13Geometry.Line) ∈ F) (hx : 0 < (thru T x).card) (hy : 4 ≤ (thru T y).card) :
    ∃ M ∈ T, ∃ N ∈ T, x ∈ M ∧ y ∈ N ∧ Disjoint M N := by
  obtain ⟨M,hm⟩ := card_pos.mp hx
  obtain ⟨m,xm⟩ := mem_thru.mp hm
  have ym : y ∉ M := by
    intro yy
    have eq := g.eq (sub m) edge ne xm yy (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    have sz := tri M m
    rw [eq,card_pair ne] at sz
    omega
  have bound := meeting_bound g sub ym
  by_contra miss
  have incl : thru T y ⊆ (thru T y).filter (fun N => ¬ Disjoint N M) := by
    intro N hn
    refine mem_filter.mpr ⟨hn,fun dis => miss ?_⟩
    exact ⟨M,m,N,(mem_thru.mp hn).1,xm,(mem_thru.mp hn).2,dis.symm⟩
  have impossible := (card_le_card incl).trans bound
  rw [tri M m] at impossible
  omega

/-- Two disjoint selected triples can remove at most one line at any point. -/
theorem erase_disjoint {T : Family} {M N : EFL13Geometry.Line} (dis : Disjoint M N) (z : Fin 13) :
    (thru T z).card ≤ (thru (T \ {M,N}) z).card + 1 := by
  have eq : thru (T \ {M,N}) z = thru T z \ thru {M,N} z := by
    ext L
    simp [thru]
    tauto
  rw [eq]
  have small : (thru {M,N} z).card ≤ 1 := by
    apply card_le_one.mpr
    intro U hu V hv
    obtain ⟨um,zu⟩ := mem_thru.mp hu
    obtain ⟨vm,zv⟩ := mem_thru.mp hv
    simp only [mem_insert,mem_singleton] at um vm
    rcases um with rfl | rfl <;> rcases vm with rfl | rfl
    · rfl
    · exact False.elim (disjoint_left.mp dis zu zv)
    · exact False.elim (disjoint_left.mp dis zv zu)
    · rfl
  have bound := le_card_sdiff (thru {M,N} z) (thru T z)
  omega

end EFLM34Overlap
