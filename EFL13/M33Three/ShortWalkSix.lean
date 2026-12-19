module
public import EFL13.M33Three.ShortWalkEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family}

theorem eight (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {p : P} (dp : degree Q p = 2) : 8 ≤ d (pairs Q) p := by
  have pos : 0 < degree Q p := by omega
  have mem : p ∈ support Q p := by
    obtain ⟨T,ht⟩ := card_pos.mp pos
    exact mem_biUnion.mpr ⟨T,ht,(mem_filter.mp ht).2⟩
  have eq : (support Q p)ᶜ.card = 8 := by rw [card_compl,Fintype.card_fin,support_size lin p pos,dp]
  rw [← eq]
  apply card_le_card_of_injOn (fun x => ({p,x} : Line))
  · intro x hx
    have out := mem_compl.mp hx
    have ne : p ≠ x := fun h => out (h ▸ mem)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(forced_pair lin cov ne).mpr ?_,by simp [ne]⟩,by simp⟩
    rintro ⟨T,ht,pt,xt,ge⟩
    exact out (mem_biUnion.mpr ⟨T,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,pt⟩,xt⟩)
  intro x hx y _ e
  change ({p,x} : Line) = {p,y} at e
  have a : x ∈ ({p,y} : Line) := e ▸ (show x ∈ ({p,x} : Line) by simp)
  exact mem_singleton.mp ((mem_insert.mp a).resolve_left (fun h => mem_compl.mp hx (h.symm ▸ mem)))

theorem covered (lin : Linear Q) (cov : Covers Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (low : ∀ p, 2 ≤ degree Q p)
    (many : 5 ≤ (ready (tri Q)).card) (c : Line → Fin 6) (ok : Valid (tri Q) c) :
    ∃ b : Line → Fin 13, Valid Q b ∧ ∀ T ∈ tri Q, (b T).val = (c T).val := by
  have eq : tri Q ∪ pairs Q = Q := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro L h
    have := sz L h
    have := cap L h
    rcases (show L.card=2 ∨ L.card=3 by omega) with e|e
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)
  have dis : Disjoint (tri Q) (pairs Q) := by
    apply disjoint_left.mpr
    intro L h k
    have := (mem_filter.mp h).2
    have := (mem_filter.mp k).2
    omega
  have bound (p : P) : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) :=
    pairs_bound lin p (by have := low p; omega)
  have room : Room (tri Q) (pairs Q) := by
    intro p
    have h := low p
    have k := bound p
    have e : d (tri Q) p = degree Q p := rfl
    omega
  have frame : Framed (pairs Q) := by
    refine ⟨∅,⟨by simp,by simp,by simp⟩,0,0,?_⟩
    intro p dp _
    have := low p
    have := bound p
    have := eight lin cov cap (p:=p) (by omega)
    omega
  obtain ⟨b,hb,k⟩ := walk (R:=pairs Q) (fun _ h => (mem_filter.mp h).2) dis room frame many c ok
  rw [eq] at hb
  exact ⟨b,hb,k⟩

theorem extendSix (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (low : ∀ p, 2 ≤ degree Q p)
    (many : 5 ≤ (univ.filter fun p => degree Q p = 3).card)
    (c : Line → Fin 6) (ok : Valid (tri Q) c) :
    ∃ b : Line → Fin 13, Valid Q b ∧ ∀ T ∈ tri Q, (b T).val = (c T).val := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro h
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have high (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  obtain ⟨b,hb,k⟩ := covered (linear_completion lin) (covers_completion Q) (length_completion sz) high
    (by intro p; change 2 ≤ d (tri (completion Q)) p; rw [same]; exact low p)
    (by rw [same]; exact many) c (by rw [same]; exact ok)
  rw [same] at k
  refine ⟨b,?_,k⟩
  intro p A ha B hb' e
  have sub : atPt Q p ⊆ atPt (completion Q) p := filter_subset_filter _ (subset_completion Q)
  exact hb p (sub ha) (sub hb') e

theorem six_suffices (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (low : ∀ p, 2 ≤ degree Q p)
    (many : 5 ≤ (univ.filter fun p => degree Q p = 3).card) (six : Six (tri Q)) :
    Colorable Q := by
  obtain ⟨c,hc⟩ := six
  have ok : Valid (tri Q) c := by
    intro p T ht U hu e
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨i,j⟩ := mem_filter.mp hu
    by_contra ne
    exact hc T a U i ne ⟨p,mem_inter.mpr ⟨b,j⟩⟩ e
  obtain ⟨b,hb,_⟩ := extendSix lin sz cap low many c ok
  refine ⟨fun T => b T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hb p (mem_filter.mpr ⟨A.property,hp⟩) (mem_filter.mpr ⟨B.property,hq⟩) e))
end EFL13M33Three.Outside.Regular.Walk
