module
public import EFL13.M33Three.QuadNineVolume
@[expose] public section
namespace EFLFan.Volume
open Finset
set_option maxHeartbeats 4800000
variable {V : Type} [DecidableEq V] [Fintype V] {H F : Edges V}
variable {k n : ℕ}

def join (lt : k < n) : Fin k ⊕ Fin (n-k) → Fin n
 | .inl i => ⟨i.val,by omega⟩
 | .inr j => ⟨k+j.val,by omega⟩

theorem join_inj (lt : k < n) : Function.Injective (join lt) := by
  intro a b eq
  cases a <;> cases b <;> simp only [join,Fin.mk.injEq] at eq <;> first | omega | congr 1; omega

/-- A colouring of the non-pairs extends without changing any of its colours
whenever the pair graph has maximum degree at most n-k. -/
theorem extend (lin : Linear (H ∪ F)) (big : ∀ M ∈ H, 3 ≤ M.card) (sz : Pairs F)
    (lt : k < Fintype.card V)
    (room : ∀ x, (atPt F x).card + k ≤ Fintype.card V)
    (c : Finset V → Fin k) (valid : Valid H c) :
    ∃ f : Finset V → Fin (Fintype.card V), Valid (H ∪ F) f ∧ ∀ T ∈ H, (f T).val = (c T).val := by
  have : Nonempty (Fin (Fintype.card V-k)) := ⟨⟨0,by omega⟩⟩
  have dis : Disjoint H F := by
    refine disjoint_left.mpr ?_
    intro M hm fm
    have := big M hm
    have := sz M fm
    omega
  have avail (x) : (atPt F x).card ≤ Fintype.card (Fin (Fintype.card V-k)) := by
    rw [Fintype.card_fin]
    have := room x
    omega
  obtain ⟨f,hf,keep⟩ := absorbCard H F c valid dis sz avail (by
    intro x y _ dx dy
    rw [Fintype.card_fin] at dx dy ⊢
    have hx := twice big x
    have hy := twice big y
    have bx := budget lin big sz x
    have by' := budget lin big sz y
    omega)
  refine ⟨join lt ∘ f,fun p _ a _ b e => hf p a b (join_inj lt e),?_⟩
  intro T h
  simp [Function.comp,keep T h,join]

theorem of_load (lin : Linear (H ∪ F)) (big : ∀ M ∈ H, 3 ≤ M.card) (sz : Pairs F)
    (lt : k < Fintype.card V) (low : ∀ x, k ≤ load H x + 1)
    (c : Finset V → Fin k) (valid : Valid H c) :
    ∃ f : Finset V → Fin (Fintype.card V), Valid (H ∪ F) f ∧ ∀ T ∈ H, (f T).val = (c T).val := by
  apply extend lin big sz lt _ c valid
  intro x
  have := budget lin big sz x
  have := low x
  omega

end EFLFan.Volume
