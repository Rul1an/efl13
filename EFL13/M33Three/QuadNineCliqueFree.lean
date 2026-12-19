module
public import EFL13.M33Three.QuadNineFieldClique
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family)

/-- Reserve the last colour for the pairwise disjoint outer triples.
Pull back a twelve-colouring on the remaining lines along a point embedding. -/
theorem cliqueFree {F : Family} {L : LL.Line}
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (σ : Point ↪ Point) (G : Family) (c : ↥G → Fin 12)
    (proper : ∀ M N : ↥G, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N)
    (sub : ∀ M ∈ F, M ∉ outer F L → M.map σ ∈ G) :
    EFL13Completion.Colorable F := by
  refine ⟨fun M => if h : M.val ∈ outer F L then Fin.last 12
    else (c ⟨M.val.map σ, sub M.val M.property h⟩).castSucc, ?_⟩
  rintro M N ne ⟨x, hx, hy⟩ eq
  dsimp only at eq
  split_ifs at eq with a b b
  · exact disjoint_left.mp (dis _ a _ b (fun e => ne (Subtype.ext e))) hx hy
  · exact Fin.castSucc_ne_last _ eq.symm
  · exact Fin.castSucc_ne_last _ eq
  · refine proper _ _ ?_ ?_ (Fin.castSucc_injective _ eq)
    · intro e
      exact ne (Subtype.ext (Finset.map_injective σ (congrArg Subtype.val e)))
    · exact ⟨σ x, mem_map_of_mem _ hx, mem_map_of_mem _ hy⟩

end EFL13M33Three.QuadNine
