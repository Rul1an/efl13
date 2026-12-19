module
public import EFL13.M33Three.PairAbsorption
public import EFL13.M33Three.AlmostColour

@[expose] public section

namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion EFLFan Finset

def pack58 : Fin 5 ⊕ Fin 8 → Fin 13
  | .inl i => ⟨i.val,by omega⟩
  | .inr j => ⟨5+j.val,by omega⟩

theorem packInj : Function.Injective pack58 := by
  intro a b eq
  cases a <;> cases b <;> simp only [pack58,Fin.mk.injEq] at eq <;> first | omega | congr 1; omega

/-- There is no condition on the number of triples, their maximum degree
or the completeness of pair coverage. The five original colours are preserved. -/
theorem extendFive {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ p, 2 ≤ degree Q p)
    (c : Line → Fin 5) (ok : Valid (tri Q) c) :
    ∃ f : Line → Fin 13, Valid Q f ∧ ∀ L ∈ tri Q, (f L).val = (c L).val := by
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
  have bound (p) := pairs_bound lin p (lt_of_lt_of_le (by decide : 0 < 2) (low p))
  have room (p) : (atPt (pairs Q) p).card ≤ Fintype.card (Fin 8) := by
    rw [Fintype.card_fin]
    have := bound p
    have := low p
    omega
  have full (p) (hp : (atPt (pairs Q) p).card = Fintype.card (Fin 8)) :
      (atPt (tri Q) p).card ≤ 2 := by
    rw [Fintype.card_fin] at hp
    change degree Q p ≤ 2
    have := bound p
    omega
  obtain ⟨f,hf,keep⟩ := absorbCard (tri Q) (pairs Q) c ok dis
    (fun _ h => (mem_filter.mp h).2) room (by
      intro p q _ dp dq
      rw [Fintype.card_fin]
      have := full p dp
      have := full q dq
      omega)
  rw [eq] at hf
  refine ⟨pack58 ∘ f,fun p _ a _ b e => hf p a b (packInj e),?_⟩
  intro L h
  simp [Function.comp,keep L h,pack58]

theorem five_suffices {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ p, 2 ≤ degree Q p) (ok : ∃ c : Line → Fin 5, Valid (tri Q) c) :
    Colorable Q := by
  obtain ⟨c,hc⟩ := ok
  obtain ⟨f,hf,_⟩ := extendFive lin sz cap low c hc
  refine ⟨fun T => f T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ e
  exact ne (Subtype.ext (hf p (mem_filter.mpr ⟨A.property,hp⟩) (mem_filter.mpr ⟨B.property,hq⟩) e))
end EFL13M33Three.Outside.Regular
