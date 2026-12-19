module
public import EFL13.Rank5Local.CyclicFits
public import EFL13.Rank5Local.CyclicGeometry
@[expose] public section
namespace EFLCyclicSupply
open Finset
private theorem fits_mono {p A B A' B'} (ha : A ⊆ A') (hb : B ⊆ B') (h : Fits p A' B') : Fits p A B := by
  refine ⟨fun i hi j hj => h.1 i (ha hi) j (ha hj), fun i hi j hj => h.2.1 i (hb hi) j (hb hj), ?_⟩
  intro c
  have up {S T : Finset E} (sub : S ⊆ T) :
      (if c ∈ S.image (edgeColor p) then 1 else 0 : Nat) ≤ (if c ∈ T.image (edgeColor p) then 1 else 0) := by
    by_cases hc : c ∈ S.image (edgeColor p)
    · simp [hc, image_subset_image sub hc]
    · simp [hc]
  exact (Nat.add_le_add (Nat.add_le_add_left (up ha) _) (up hb)).trans (h.2.2 c)

/-- Choose the six additional pairs and the six-colouring simultaneously. Each point
gets its pair with owner p y, all three extra anchors get two, and each colour is used
at most three times among the five anchors, including both marked matchings. -/
theorem simultaneous (A B : Finset E) (ha : Matching A) (hb : Matching B) :
    ∃ p : Fin 12, Geometry p ∧ Fits p A B := by
  obtain ⟨i, hi⟩ := has_completion A ha
  obtain ⟨j, hj⟩ := has_completion B hb
  exact ⟨choice i j, geometries _, fits_mono hi hj (fit_table i j)⟩

end EFLCyclicSupply
