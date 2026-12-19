module
public import EFL13.M33Three.TriangleCover
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TripleLow
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S : Family} {x y z : Fin 13} {c : Line → Fin 6}

theorem cover (b : Balanced Q) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ok : Six (tri Q)) (D : Line) (sub : D ⊆ low Q 2) :
    ∃ E A, E.card ≤ D.card ∧ Partial Q A E ∧ ∀ x ∈ D, Taken Q A x := by
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨B,h⟩ := start b ok
    exact ⟨∅,B,le_rfl,h,by simp⟩
  | @insert p D out ih =>
    obtain ⟨E,B,n,u,prev⟩ := ih ((subset_insert _ _).trans sub)
    rw [card_insert_of_notMem out]
    by_cases done : Taken Q B p
    · exact ⟨E,B,by omega,u,fun y hy => (mem_insert.mp hy).elim (fun e => e.symm ▸ done) (prev y)⟩
    have lowP := sub (mem_insert_self _ _)
    have dp := (mem_filter.mp lowP).2
    have size := card_le_card sub
    rw [card_insert_of_notMem out,b.twos] at size
    obtain ⟨w,pw,dw,away⟩ := spare_pair b lin cov cap lowP (E:=E) (by omega)
    have a : atPt B p ⊆ atPt (tri Q) p := by
      intro T ht
      obtain ⟨tb,pt⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨?_,pt⟩
      by_contra no
      exact done ⟨T,(u.extra T tb no).1,tb,pt⟩
    have d : atPt B w ⊆ atPt (tri Q) w := by
      intro T ht
      obtain ⟨tb,wt⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨?_,wt⟩
      by_contra no
      exact away ((u.extra T tb no).2 wt)
    have le : (atPt B p).card ≤ 2 := (card_le_card a).trans dp.le
    have lw : (atPt B w).card ≤ 3 := (card_le_card d).trans dw
    refine ⟨insert w E,insert {p,w} B,(card_insert_le _ _).trans (by omega),
      ⟨add_pair u.ok (by omega),u.sub.trans (subset_insert _ _),?_,?_⟩,?_⟩
    · intro T ht miss
      rcases mem_insert.mp ht with rfl|tb
      · exact ⟨pw,insert_subset (mem_union_left _ lowP)
          (singleton_subset_iff.mpr (mem_union_right _ (mem_insert_self _ _)))⟩
      obtain ⟨tp,inc⟩ := u.extra T tb miss
      exact ⟨tp,inc.trans (union_subset_union Subset.rfl (subset_insert _ _))⟩
    · exact fun y hy z hz inQ => mem_insert_of_mem (u.internal y hy z hz inQ)
    intro y hy
    rcases mem_insert.mp hy with rfl|old
    · exact ⟨_,pw,mem_insert_self _ _,by simp⟩
    obtain ⟨T,tp,tb,yt⟩ := prev y old
    exact ⟨T,tp,mem_insert_of_mem tb,yt⟩

theorem extend (b : Balanced Q) (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (sixT : Six (tri Q)) : Colorable Q := by
  obtain ⟨E,A,_,u,taken⟩ := cover b lin cov cap sixT _ Subset.rfl
  let R := pairs Q \ A
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have bound (p) : (atPt R p).card ≤ 7 ∧ ((atPt R p).card = 7 → p ∈ low Q 2) := by
    have mn := b.lower p
    have top := pairs_bound lin p (by omega)
    by_cases dp : degree Q p = 2
    · have hp : p ∈ low Q 2 := mem_filter.mpr ⟨mem_univ _,dp⟩
      obtain ⟨T,ht,ta,pt⟩ := taken p hp
      have incl : atPt R p ⊂ atPt (pairs Q) p :=
        ⟨filter_subset_filter _ sdiff_subset,fun rev =>
          (mem_sdiff.mp (mem_filter.mp (rev (mem_filter.mpr ⟨ht,pt⟩))).1).2 ta⟩
      have := card_lt_card incl
      exact ⟨by omega,fun _ => hp⟩
    have incl : atPt R p ⊆ atPt (pairs Q) p := filter_subset_filter _ sdiff_subset
    have := card_le_card incl
    omega
  have apart (p q) (inR : ({p,q} : Line) ∈ R) (d : (atPt R p).card = 7) : (atPt R q).card < 7 := by
    by_contra! hi
    obtain ⟨pq,no⟩ := mem_sdiff.mp inR
    exact no (u.internal p ((bound p).2 d) q ((bound q).2 (le_antisymm (bound q).1 hi)) pq)
  obtain ⟨d,hd⟩ := independent (C:=Fin 7) R pair (by simpa using fun p => (bound p).1) (by simpa using apart)
  have ok := u.ok
  have triA := u.sub
  obtain ⟨f,hf⟩ := ok
  have paint (T) (ht : T ∈ Q) (nr : T ∉ R) : T ∈ A := by
    by_cases eq : T.card = 2
    · exact Classical.byContradiction fun no => nr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,eq⟩,no⟩)
    have := sz T ht
    have := cap T ht
    exact triA (mem_filter.mpr ⟨ht,by omega⟩)
  let u := fun T => (⟨(f T).val,by have := (f T).isLt; omega⟩ : Fin 13)
  let v := fun T => (⟨6+(d T).val,by have := (d T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T.val ∈ R then v T.val else u T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ eq
  have diff : A.val ≠ B.val := fun e => ne (Subtype.ext e)
  dsimp only at eq
  have he := congrArg Fin.val eq
  split at he <;> split at he <;> simp only [u,v] at he
  · rename_i hA hB
    have same : d A.val = d B.val := Fin.ext (Nat.add_left_cancel he)
    exact diff (hd p (mem_filter.mpr ⟨hA,hp⟩) (mem_filter.mpr ⟨hB,hq⟩) same)
  · have := (f B.val).isLt; omega
  · have := (f A.val).isLt; omega
  · rename_i hA hB
    exact hf _ (paint _ A.property hA) _ (paint _ B.property hB) diff ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩ (Fin.ext he)
end EFL13M33Three.Outside.Regular.TripleLow
