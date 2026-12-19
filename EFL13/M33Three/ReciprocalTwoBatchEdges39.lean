module
public import EFL13.M33Three.ReciprocalTwoBatchProof39
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL Stripe3 EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
theorem certifiedEdges {E : List ℕ} {T : Family} {t : Rep}
    (ls : Listed T t) (tr : ∀ M ∈ T, M.card = 3)
    (all : ∀ x ∈ edges t, x ∈ t ∨ x ∈ E)
    (P : List LL.Line) (eq : P.map mask = E)
    (sound : ∀ e ∈ P, e.card = 2 ∧ e ⊆ firstNine ∧ ∀ M ∈ T, ¬ e ⊆ M) :
    (Pairs39 T).image mask = E.toFinset := by
  ext i
  rw [List.mem_toFinset,mem_image]
  constructor
  · rintro ⟨e,m,rfl⟩
    obtain ⟨em,two,_⟩ := mem_filter.mp m
    rcases all _ (listed_edges ls em) with a|b
    · have h := List.mem_toFinset.mpr a
      rw [← ls] at h
      obtain ⟨N,v,f⟩ := mem_image.mp h
      have := tr N v
      rw [mask_injective f] at this
      omega
    exact b
  intro hi
  rw [← eq] at hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  obtain ⟨two,sub,f⟩ := sound e he
  exact ⟨e,mem_filter.mpr ⟨mem_union_right _
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,two⟩,f⟩),two,sub⟩,rfl⟩
end EFL13M33Three.QuadNine.Mono39
