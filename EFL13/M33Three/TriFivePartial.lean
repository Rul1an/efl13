module
public import EFL13.M33Three.TriFiveFinish
@[expose] public section
namespace EFL13M33Three.TriFive
open EFL13Geometry EFL13Completion Finset BKW NineSplit

open Outside
theorem fromExtension {layer : Seven.Layer} (nf : NF 4 4 layer)
    (cat : ∀ s ∈ layer, Catalogue8 s) (ext : Extension)
    (Q : Finset (Finset (Fin 13)))
    (lin : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (t : (Q.filter (fun L => L.card = 3)).card = 13) :
    ∃ f : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → f L ≠ f M := by
  have same : tri (completion Q) = tri Q := by
    ext L
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨(mem_union.mp m).resolve_right ?_,l⟩
      intro bad
      have := (mem_missing.mp bad).1
      omega
    intro h
    exact mem_filter.mpr ⟨subset_completion Q (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have high (L) (l : L ∈ completion Q) : L.card ≤ 3 := by
    rcases mem_union.mp l with h|h
    · exact cap _ h
    rw [(mem_missing.mp h).1]
    decide
  have n : count (completion Q) 3 = 13 := by
    change (tri (completion Q)).card = 13
    rw [same]
    exact t
  exact of_completion (finish13 nf cat ext (linear_completion lin) n
    (length_completion sz) high (covers_completion Q))
end EFL13M33Three.TriFive
