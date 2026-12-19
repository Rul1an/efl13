module
public import EFL13.M33Three.ShortWalkGifts
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q H R : Family} {x y : P}

theorem correct (pair : Pairs R) (dis : Disjoint H R) (small : d R x ≤ 7) (other : d R y ≤ 8)
    (rest : ∀ p, p ≠ x → p ≠ y → d R p ≤ 6) (heavy : d R y = 8 → d H y = 2)
    (many : 5 ≤ (ready H).card) (c : Line → C) (ok : Valid H c) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b := by
  by_cases dy : d R y = 8
  · obtain ⟨z,e,dz⟩ := hit pair dy (heavy dy) many
    have fresh : ({y,z} : Line) ∉ H := fun h => disjoint_left.mp dis h e
    obtain ⟨u,hu,_⟩ := paint c ok fresh (by have := heavy dy; omega)
    have lim (p) : d (R.erase {y,z}) p ≤ 7 := by
      have n := dec e p
      by_cases py : p = y
      · subst p; simp [dy] at n; omega
      by_cases px : p = x
      · subst p; omega
      have := rest p px py
      omega
    have tail (p) (px : p ≠ x) (py : p ≠ y) : d (R.erase {y,z}) p ≤ 6 := by
      have := rest p px py
      have := dec e p
      omega
    obtain ⟨b,hb,_⟩ := last (fun _ h => pair _ (mem_erase.mp h).2) lim
      (thin_two (fun _ h => pair _ (mem_erase.mp h).2) tail) u hu
    have eq : insert {y,z} H ∪ R.erase {y,z} = H ∪ R := by
      rw [insert_union,← union_insert,insert_erase e]
    rw [eq] at hb
    exact ⟨b,hb⟩
  have lim (p) : d R p ≤ 7 := by
    by_cases px : p = x
    · exact px.symm ▸ small
    by_cases py : p = y
    · subst p; omega
    have := rest p px py
    omega
  obtain ⟨b,hb,_⟩ := last pair lim (thin_two pair rest) c ok
  exact ⟨b,hb⟩

theorem two (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (top : ∀ p, degree Q p ≤ 3) (dx : degree Q x ≤ 1) (dy : 2 ≤ degree Q y)
    (rest : ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p) (hi : count Q 3 ≤ 12)
    (sixT : Six (tri Q)) : Colorable Q := by
  obtain ⟨c,ok,small⟩ := balance hi sixT
  obtain ⟨f,inj,good⟩ := hall top dx small
  obtain ⟨b,hb⟩ := gifts ok f good
  let M := moved Q x f
  let R := pairs Q \ M
  let H := tri Q ∪ M
  have incl (p) : atPt R p ⊆ atPt (pairs Q) p := filter_subset_filter _ sdiff_subset
  have le (p) (low : 2 ≤ degree Q p) :
      d R p ≤ d (pairs Q) p ∧ d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) :=
    ⟨card_le_card (incl p),pairs_bound lin p (by omega)⟩
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have dis : Disjoint H R := by
    apply disjoint_left.mpr
    intro T ht hr
    rcases mem_union.mp ht with t|t
    · have := (mem_filter.mp t).2
      have := pair T hr
      omega
    exact (mem_sdiff.mp hr).2 t
  have lim (p) (px : p ≠ x) (py : p ≠ y) : d R p ≤ 6 := by
    have h := rest p px py
    have := le p (by omega)
    omega
  have k := le y dy
  have heavy (full : d R y = 8) : d H y = 2 := by
    have eq : atPt R y = atPt (pairs Q) y :=
      eq_of_subset_of_card_le (incl y) (show d (pairs Q) y ≤ d R y by omega)
    have same : atPt H y = atPt (tri Q) y := by
      apply Subset.antisymm _ (filter_subset_filter _ subset_union_left)
      intro T ht
      obtain ⟨m,pt⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,pt⟩
      intro j
      have h : T ∈ atPt R y := by rw [eq]; exact mem_filter.mpr ⟨(mem_filter.mp j).1,pt⟩
      exact (mem_sdiff.mp (mem_filter.mp h).1).2 j
    rw [d,same]
    change degree Q y = 2
    omega
  obtain ⟨v,hv⟩ := correct pair dis (left Q x inj) (by omega) lim heavy (enough top rest f) b hb
  have sub : Q ⊆ H ∪ R := by
    intro T ht
    by_cases t : T.card = 2
    · by_cases m : T ∈ M
      · exact mem_union_left _ (mem_union_right _ m)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,t⟩,m⟩)
    have := sz T ht
    have := cap T ht
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,by omega⟩))
  refine ⟨fun T => v T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hv p (mem_filter.mpr ⟨sub A.property,hp⟩)
    (mem_filter.mpr ⟨sub B.property,hq⟩) e))
end EFL13M33Three.Outside.Regular.Walk
