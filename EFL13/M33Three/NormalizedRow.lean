module
public import EFL13.M33Three.CoreInSpace
public import EFL13.M33Three.RealStars
public import EFL13.M33Three.CoreOrbit
public import EFL13.M33Three.Normalize
@[expose] public section

namespace EFL13M33Stars
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Three Finset

def centre (i : Fin 5) : Fin 13 := ⟨pivot i, by revert i; decide⟩

private theorem legal (i : Fin 5) : legalComplete (anchors i) (centre i) := by
  unfold legalComplete
  revert i
  decide +kernel

theorem anchor_sizes (i : Fin 5) : ∀ a ∈ anchors i, (line a).card = 4 := by
  revert i
  decide +kernel

theorem physical_reps (i : Fin 5) : ({rep i 0,rep i 1,rep i 2} : Family) = decoded (anchors i) := by
  revert i
  decide +kernel

/-- Only geometric colour theorems for the finite list of roots remain. -/
theorem normalized_row (i : Fin 5) (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4)
    (shape : Q.filter (fun L => L.card = 4) = decoded (anchors i))
    (col : ∀ target ∈ roots i, CoreSol (decoded target)) : Colorable Q := by
  have asQ (a) (ha : a ∈ anchors i) : line a ∈ Q ∧ (line a).card = 4 := by
    have h : line a ∈ Q.filter (fun L => L.card = 4) := by
      rw [shape]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr ha)
    exact mem_filter.mp h
  have long (L) (hL : L ∈ Q) (large : 4 ≤ L.card) : ∃ a ∈ anchors i, line a = L := by
    have quad : L ∈ Q.filter (fun K => K.card = 4) := mem_filter.mpr ⟨hL,le_antisymm (size L hL).2 large⟩
    rw [shape] at quad
    obtain ⟨a,ha,eq⟩ := mem_image.mp quad
    exact ⟨a,List.mem_toFinset.mp ha,eq⟩
  obtain ⟨target,ht,e,eq⟩ := real_star i Q lin
  apply core_orbit e eq (col target ht) Q lin (fun L h => (size L h).1)
  · exact core_subset _ _ (legal i) Q lin cover asQ long
  · intro L hL large
    obtain ⟨a,ha,rfl⟩ := long L hL large
    apply mem_image_of_mem
    apply List.mem_toFinset.mpr
    exact List.mem_append_left _ (List.mem_append_left _ ha)

end EFL13M33Stars
