module
public import EFL13.M33Three.MaskCompletion
@[expose] public section
namespace EFL13M33Three.ExtraPalette
open EFL13Geometry EFL13Completion Finset

/-- A base line obstructs an added line only when their physical intersection has size one. -/
def Available (B : Family) (base : Line → Fin 13) (T : Line) (k : Fin 13) : Prop :=
  ∀ L ∈ B, (L ∩ T).card = 1 → base L ≠ k

/-- Distinct representatives from the local lists extend a shared base colouring to the whole space. -/
theorem extend {Q B E : Family} (lin : Linear Q) (contain : ∀ L ∈ Q, L ∉ E → L ∈ B)
    (base shade : Line → Fin 13)
    (proper : ∀ L ∈ B, ∀ T ∈ B, L ≠ T → (L ∩ T).Nonempty → base L ≠ base T)
    (avail : ∀ T ∈ E, Available B base T (shade T))
    (distinct : Set.InjOn shade (↑E : Set Line)) : Colorable Q := by
  classical
  let c (L : ↥Q) := if L.val ∈ E then shade L.val else base L.val
  refine ⟨c,?_⟩
  intro L T ne meet
  have neq : L.val ≠ T.val := fun e => ne (Subtype.ext e)
  obtain ⟨p,hp,ht⟩ := meet
  have non : (L.val ∩ T.val).Nonempty := ⟨p,mem_inter.mpr ⟨hp,ht⟩⟩
  have one : (L.val ∩ T.val).card=1 := Nat.le_antisymm (lin _ L.property _ T.property neq) (card_pos.mpr non)
  by_cases lh : L.val ∈ E <;> by_cases th : T.val ∈ E
  · simpa [c,lh,th] using (fun e => neq (distinct lh th e) : shade L.val ≠ shade T.val)
  · have eq : (T.val ∩ L.val).card=1 := (congrArg card (inter_comm _ _)).trans one
    simpa [c,lh,th] using (avail L.val lh _ (contain _ T.property th) eq).symm
  · simpa [c,lh,th] using avail T.val th _ (contain _ L.property lh) one
  · simpa [c,lh,th] using proper _ (contain _ L.property lh) _ (contain _ T.property th) neq non

/-- The completion of the known core contains all retained two-point lines. -/
theorem retained {Q K E : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (core : K ⊆ Q) (long : ∀ L ∈ Q, 3 ≤ L.card → L ∈ K ∪ E)
    {L : Line} (hl : L ∈ Q) (he : L ∉ E) : L ∈ completion K := by
  by_cases old : L ∈ K
  · exact subset_completion _ old
  · apply mem_union_right _ (mem_missing.mpr ⟨?_,?_⟩)
    · have low := sz _ hl
      by_contra! h
      have hi : 3 ≤ L.card := by omega
      exact old ((mem_union.mp (long _ hl hi)).resolve_right he)
    · intro T ht sub
      have le := lin _ hl _ (core ht) (fun eq => old (eq ▸ ht))
      rw [inter_eq_left.mpr sub] at le
      have := sz _ hl
      omega
end EFL13M33Three.ExtraPalette
