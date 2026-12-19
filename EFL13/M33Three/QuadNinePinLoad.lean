module
public import EFL13.M33Three.QuadNinePinMove
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}
theorem Order4.pinLoad (T : Order4 F L) (S : Quad F L)
    (a : 3 ≤ (T.R 0).card) (b : 3 ≤ (T.R 1).card)
    (c : (T.R 2).card = 2) (d : (T.R 3).card = 1)
    {p : Lab} {u : Shade} (lab : Set.InjOn p (↑(outside L) : Set Point))
    (six : 6 ≤ (free (outside L) p u (T.R 3)).card) (H : Line → Fin 4) :
    ∃ B, PartialRows F L (combined F L p u H) B ∧ ∀ x ∈ L, 6 ≤ 2*r F L x + (B x).card := by
  let W (i : Fin 4) := cells p (free (outside L) p u (T.R i))
  have two : 2 ≤ (W 2).card := by
    have := (T.edge S 2).capacity S.nine lab u
    rw [c] at this
    unfold W
    rw [cells_card]
    exact this
  have enough : 6 ≤ (W 3).card := by unfold W; rw [cells_card];exact six
  obtain ⟨K,sub,sz⟩ := exists_subset_card_eq two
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
    · have h := le_card_sdiff K (W 3)
      rw [d,show B 3 = W 3 \ K by simp [B]]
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
