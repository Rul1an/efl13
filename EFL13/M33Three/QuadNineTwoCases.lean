module
public import EFL13.M33Three.QuadNineDone6Y10
public import EFL13.M33Three.QuadNineDone6Y13
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear count)
open Walk8
theorem outer_completion (Q : Family) (L : Line) : outer (completion Q) L = outer Q L := by
  ext M
  constructor
  · intro h
    obtain ⟨m,c⟩ := mem_filter.mp h
    obtain ⟨q,d⟩ := mem_filter.mp m
    rcases mem_union.mp q with a|b
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,d⟩,c⟩
    have := (mem_missing.mp b).1
    omega
  · intro h
    obtain ⟨m,c⟩ := mem_filter.mp h
    obtain ⟨q,d⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨subset_completion Q q,d⟩,c⟩

theorem twoCases {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (total : 8 ≤ count Q 3) (σ : Point ↪ Point)
    (lab : (outside L).map σ = firstNine)
    (shape : reprOf (outer Q L) σ [26,104,176,196,292,336,392] ∨
       reprOf (outer Q L) σ [28,104,164,208,304,324,392]) : Colorable Q := by
  have S := makeQuad sz lin hl four cap total
  let V : Layer := [[26,104,176,196,292,336,392],[28,104,164,208,304,324,392]]
  apply of_completion
  apply S.viaFlex (eps := V) (s := (outer Q L).card) (by rw [outer_completion])
  · intro D h size
    rw [outer_completion] at h
    have e := eq_of_subset_of_card_le h size.ge
    subst D
    rcases shape with a|b
    · exact ⟨_,List.mem_cons_self,σ,lab,a⟩
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,σ,lab,b⟩
  · intro r hr
    simp only [V,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact Pack6.Y10.solved.toFlex
    exact Pack6.Y13.solved
end EFL13M33Three.QuadNine
