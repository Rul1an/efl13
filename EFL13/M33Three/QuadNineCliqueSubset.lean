module
public import EFL13.M33Three.QuadNineFieldClique
public import EFL13.M33Three.QuadNineMove
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)

def cliqueCore (F : Family) (L : Line) : Family := insert L (Anc F L)

/-- Only pairs and outer triples can be absent from the core.
Linearity forces each such pair to be added by completion after relabelling. -/
theorem cliqueSubsetCompletion {F : Family} {L : Line}
    (S : Quad F L) (τ : Point ↪ Point) (G : Family)
    (eq : send τ (cliqueCore F L) = G)
    (M : Line) (m : M ∈ F) (no : M ∉ outer F L) :
    M.map τ ∈ EFL13Completion.completion G := by
  subst G
  by_cases core : M ∈ cliqueCore F L
  · exact subset_completion _ (mem_image_of_mem (fun e => e.map τ) core)
  have ne : M ≠ L := fun e => core (mem_insert.mpr (.inl e))
  have small : M.card = 2 := by
    have lo := S.g.size M m
    have hi := S.cap M m ne
    by_contra h
    have three : M.card = 3 := by omega
    have hit : ¬ Disjoint M L := fun d =>
      no (mem_filter.mpr ⟨mem_filter.mpr ⟨m,d⟩,three⟩)
    have one := S.g.linear M m L S.hl ne
    have total := card_sdiff_add_card_inter M L
    exact core (mem_insert.mpr (.inr (mem_filter.mpr ⟨m,ne,hit,by omega⟩)))
  refine mem_union_right _ (mem_missing.mpr ⟨by rw [card_map,small], ?_⟩)
  intro N hn sub
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hn
  have haF : A ∈ F := by
    rcases mem_insert.mp ha with rfl | anc
    · exact S.hl
    exact (mem_filter.mp anc).1
  have off : M ≠ A := fun e => core (e.symm ▸ ha)
  have bound := S.g.linear M m A haF off
  rw [inter_eq_left.mpr (map_subset_map.mp sub),small] at bound
  omega

end EFL13M33Three.QuadNine
