module
public import EFL13.M33Three.ShortSpareEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {x : P}

theorem zeroCover (lin : Linear Q) (cov : Covers Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) (dx : degree Q x = 0) : Colorable Q := by
  by_cases large : 12 ≤ count Q 3
  · exact twelve_through_thirteen lin sz cap top large
  by_cases low : ∀ p, p ≠ x → 2 ≤ degree Q p
  · exact starCover lin cov sz cap top lo (by omega) dx low
  push Not at low
  obtain ⟨y,ne,dy⟩ := low
  by_cases zero : degree Q y = 0
  · exact twins lin sz cap top lo ne.symm dx zero
  exact spareCover lin cov sz cap top lo ne.symm dx (by omega)

theorem outsidePoint (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) (dx : degree Q x = 0) : Colorable Q := by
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
  have deg (p) : degree (completion Q) p = degree Q p := by unfold degree; rw [same]
  exact of_completion (zeroCover (linear_completion lin) (covers_completion Q) (length_completion sz)
    high (fun p => (deg p).le.trans (top p))
    (by change 11 ≤ (tri (completion Q)).card; rw [same]; exact lo) ((deg x).trans dx))
end EFL13M33Three.Outside.Regular.Walk
