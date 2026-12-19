module
public import EFL13.M33Three.QuadNineWideMove
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem takeTwo {X : Type} [DecidableEq X] (U V : Finset X)
    (u : 2 ≤ U.card) (v : 2 ≤ V.card) (both : 4 ≤ (U ∪ V).card) :
    ∃ K ⊆ U, K.card = 2 ∧ 2 ≤ (V \ K).card := by
  by_cases many : 2 ≤ (U \ V).card
  · obtain ⟨K,h,e⟩ := exists_subset_card_eq many
    have same : V \ K = V := by
      exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ m k => (mem_sdiff.mp (h k)).2 m)
    exact ⟨K,h.trans sdiff_subset,e,by rwa [same]⟩
  have rem : 2 - (U \ V).card ≤ (U \ (U \ V)).card := by
    have : U.card - (U \ V).card ≤ (U \ (U \ V)).card := le_card_sdiff _ _
    omega
  obtain ⟨D,s,t⟩ := exists_subset_card_eq rem
  have sep : Disjoint (U \ V) D := disjoint_left.mpr fun _ m k => (mem_sdiff.mp (s k)).2 m
  have card : (U \ V).card + V.card = (U ∪ V).card := by
    rw [← card_union_of_disjoint sdiff_disjoint,sdiff_union_self_eq_union]
  have equal : V \ ((U \ V) ∪ D) = V \ D := by ext; simp; tauto
  refine ⟨(U \ V) ∪ D,union_subset sdiff_subset (s.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint sep];omega
  · rw [equal]
    have : V.card - D.card ≤ (V \ D).card := le_card_sdiff _ _
    omega


theorem Order4.wideLoad (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2)) {p : Lab} {u : Shade} (lab : Set.InjOn p (↑(outside L) : Set Point))
    (h : 4 ≤ (free (outside L) p u (T.R 2)).card)
    (k : 4 ≤ (free (outside L) p u (T.R 3)).card)
    (both : 6 ≤ (free (outside L) p u (T.R 2) ∪ free (outside L) p u (T.R 3)).card)
    (H : Line → Fin 4) :
    ∃ B, PartialRows F L (combined F L p u H) B ∧ ∀ x ∈ L, 6 ≤ 2*r F L x + (B x).card := by
  let W (i : Fin 4) := cells p (free (outside L) p u (T.R i))
  simp only [Order4.form,Prod.mk.injEq] at form
  have cap : 2 ≤ (W 1).card := by
    have low := (T.edge S 1).capacity S.nine lab u
    rw [form.2.1,lo] at low
    unfold W
    rw [cells_card];omega
  obtain ⟨J,subJ,sJ⟩ := exists_subset_card_eq cap
  have cap2 : 4 ≤ (W 2).card := by unfold W;rw [cells_card];exact h
  have cap3 : 4 ≤ (W 3).card := by unfold W;rw [cells_card];exact k
  have total : 6 ≤ (W 2 ∪ W 3).card := by unfold W;rw [cells_both];exact both
  have t2 : 2 ≤ (W 2 \ J).card := by have := le_card_sdiff J (W 2);omega
  have t3 : 2 ≤ (W 3 \ J).card := by have := le_card_sdiff J (W 3);omega
  have tot : 4 ≤ (W 2 \ J ∪ W 3 \ J).card := by
    rw [← union_sdiff_distrib]
    have := le_card_sdiff J (W 2 ∪ W 3)
    omega
  obtain ⟨K,sub,sz,enough⟩ := takeTwo _ _ t2 t3 tot
  let B (i : Fin 4) := if i=1 then J else if i=2 then K else if i=3 then (W 3 \ J) \ K else ∅
  have inc (i) : B i ⊆ W i := by
    unfold B
    split
    · subst i;exact subJ
    split
    · subst i;exact sub.trans sdiff_subset
    split
    · subst i;exact sdiff_subset.trans sdiff_subset
    exact empty_subset _
  have split (i) {z} (m : z ∈ B i) :
      (i=1 ∧ z ∈ J) ∨ (i=2 ∧ z ∈ K ∧ z ∉ J) ∨ (i=3 ∧ z ∉ K ∧ z ∉ J) := by
    unfold B at m
    split at m
    · exact .inl ⟨by assumption,m⟩
    split at m
    · exact .inr (.inl ⟨by assumption,m,(mem_sdiff.mp (sub m)).2⟩)
    split at m
    · exact .inr (.inr ⟨by assumption,(mem_sdiff.mp m).2,(mem_sdiff.mp (mem_sdiff.mp m).1).2⟩)
    simp at m
  have size (i) : 6 ≤ 2*(T.R i).card + (B i).card := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · omega
    · rw [form.2.1,show B 1 = J by simp [B],sJ]
    · rw [form.2.2.1,show B 2 = K by simp [B],sz]
    · rw [form.2.2.2,show B 3 = (W 3 \ J) \ K by simp [B]]
      omega
  refine ⟨fun x => B (T.index x),⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx z m
    have h := inc _ m
    unfold W Order4.R at h
    rw [T.back x hx] at h
    exact S.spareCell H lab hx h
  · exact fun x _ => (cells_points _ _).mono (show (↑(B (T.index x)) : Set Cell) ⊆ ↑(W (T.index x)) from inc _)
  · intro x _
    have subY : free (outside L) p u (T.R (T.index x)) ⊆ outside L :=
      fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
    exact (cells_shades lab subY).mono (show (↑(B (T.index x)) : Set Cell) ⊆ ↑(W (T.index x)) from inc _)
  · intro x hx y hy z m n
    apply T.unique hx hy
    have i := split _ m
    have j := split _ n
    rcases i with ⟨e,g⟩|⟨e,g,w⟩|⟨e,g,w⟩ <;> rcases j with ⟨f,l⟩|⟨f,l,v⟩|⟨f,l,v⟩ <;> first | exact e.trans f.symm | contradiction
  · intro x hx
    have r := size (T.index x)
    rw [T.size S,T.back x hx] at r
    exact r
end EFL13M33Three.QuadNine
