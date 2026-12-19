module
public import EFL13.M33Three.QuadNinePinMove
public import EFL13.M33Three.QuadNineTwinSlots
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask)
set_option maxHeartbeats 4200000
variable {F A B C D : Family} {L : Line}
theorem twinsMove (banks : ∀ t ∈ duo8, Twins t) (nine : (outside L).card = 9)
    (a : Row (outside L) A) (b : Row (outside L) B) (off : Disjoint A B)
    (c : Row (outside L) C) (sc : C.card = 1) (d : Row (outside L) D)
    (sd : D.card = 1) (apart : Disjoint C D) :
    ∃ p u, Set.InjOn p (↑(outside L) : Set Point) ∧ Rainbow p u A ∧
      Rainbow p u B ∧ Rainbow p u C ∧ Rainbow p u D ∧
      8 ≤ (free (outside L) p u C ∪ free (outside L) p u D).card := by
  obtain ⟨U,V,au,bv,ru,rv,su,sv,sep⟩ := extendPair nine a b off
  obtain ⟨t,mt,σ,base,f,g⟩ := normalPair nine ru rv su sv sep
  have move {R : Family} {r : Rep} (h : reprOf R σ r) : (send σ R).image mask = r.toFinset := by
    rw [send,image_image];exact h
  obtain ⟨p,u,lab,ra,rb,rc,rd,both⟩ := banks t mt (send σ U) (send σ V) (send σ C) (send σ D)
    (move f) (move g) (base ▸ c.sendTo σ) (base ▸ d.sendTo σ) ((send_size σ C).trans sc)
    ((send_size σ D).trans sd) (send_apart σ apart)
  refine ⟨p ∘ σ,u,?_,ra.pull.shrink au,rb.pull.shrink bv,rc.pull,rd.pull,?_⟩
  · rw [← base] at lab
    intro i hi j hj h
    exact σ.injective (lab (mem_map_of_mem σ hi) (mem_map_of_mem σ hj) h)
  rw [← base,free_send,free_send,← map_union,card_map] at both
  exact both

theorem takeFour {X : Type} [DecidableEq X] (U V : Finset X)
    (u : 4 ≤ U.card) (v : 4 ≤ V.card) (both : 8 ≤ (U ∪ V).card) :
    ∃ K ⊆ U, K.card = 4 ∧ 4 ≤ (V \ K).card := by
  by_cases many : 4 ≤ (U \ V).card
  · obtain ⟨K,h,e⟩ := exists_subset_card_eq many
    have same : V \ K = V := by
      exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ m k => (mem_sdiff.mp (h k)).2 m)
    exact ⟨K,h.trans sdiff_subset,e,by rwa [same]⟩
  have rem : 4 - (U \ V).card ≤ (U \ (U \ V)).card := by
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

theorem Order4.twinLoad (T : Order4 F L) (S : Quad F L)
    (a : 3 ≤ (T.R 0).card) (b : 3 ≤ (T.R 1).card)
    (c : (T.R 2).card = 1) (d : (T.R 3).card = 1)
    {p : Lab} {u : Shade} (lab : Set.InjOn p (↑(outside L) : Set Point))
    (both : 8 ≤ (free (outside L) p u (T.R 2) ∪ free (outside L) p u (T.R 3)).card) (H : Line → Fin 4) :
    ∃ B, PartialRows F L (combined F L p u H) B ∧ ∀ x ∈ L, 6 ≤ 2*r F L x + (B x).card := by
  let W (i : Fin 4) := cells p (free (outside L) p u (T.R i))
  have cap (i) (eq : (T.R i).card = 1) : 4 ≤ (W i).card := by
    have h := (T.edge S i).capacity S.nine lab u
    rw [eq,lo] at h
    unfold W
    rw [cells_card]
    omega
  have total : 8 ≤ (W 2 ∪ W 3).card := by unfold W; rw [cells_both];exact both
  obtain ⟨K,sub,sz,enough⟩ := takeFour _ _ (cap 2 c) (cap 3 d) total
  let B (i : Fin 4) := if i=2 then K else if i=3 then W 3 \ K else ∅
  have inc (i) : B i ⊆ W i := by
    unfold B
    split
    · subst i;exact sub
    split
    · subst i;exact sdiff_subset
    exact empty_subset _
  have split (i) {z} (h : z ∈ B i) : (i = 2 ∧ z ∈ K) ∨ (i = 3 ∧ z ∉ K) := by
    unfold B at h
    split at h
    · exact .inl ⟨by assumption,h⟩
    split at h
    · exact .inr ⟨by assumption,(mem_sdiff.mp h).2⟩
    simp at h
  have size (i) : 6 ≤ 2*(T.R i).card + (B i).card := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · omega
    · omega
    · rw [c,show B 2 = K by simp [B],sz]
    · rw [d,show B 3 = W 3 \ K by simp [B]]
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
    rcases split _ m with ⟨e,g⟩|⟨e,g⟩ <;> rcases split _ n with ⟨f,k⟩|⟨f,k⟩
    · exact e.trans f.symm
    · exact (k g).elim
    · exact (g k).elim
    exact e.trans f.symm
  · intro x hx
    have h := size (T.index x)
    rw [T.size S,T.back x hx] at h
    exact h
end EFL13M33Three.QuadNine
