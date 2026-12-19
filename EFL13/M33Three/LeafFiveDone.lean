module
public import EFL13.M33Three.LeafFiveCovered
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
open EFL13M33Three.Outside.ShortPure

theorem coveredThree (lin : Linear Q) (cov : Covers Q) (sz : ∀ U ∈ Q, 2 ≤ U.card)
    (cap : ∀ U ∈ Q, U.card ≤ 3) (lo : 11 ≤ count Q 3) (top : ∀ x, degree Q x ≤ 3) :
    Colorable Q := by
  apply reduceSingle lin sz cap lo top
  rintro ⟨t,six,low,_⟩ h1 h2 _
  obtain ⟨p,hp⟩ := card_eq_one.mp h1
  have one (z : P) : degree Q z = 1 ↔ z = p := by
    have e := Finset.ext_iff.mp hp z
    simpa using e
  let J := univ.filter fun z => degree Q z = 2
  have two (z) : z ∈ J ↔ degree Q z = 2 := by simp [J]
  have dp := (one p).mpr rfl
  have ext : p ∉ J := by rw [two,dp]; decide
  refine fiveCovered lin cov sz cap ext h2 dp (fun x hx => (two x).mp hx) ?_ t.le six
  intro x hx
  simp only [mem_insert,not_or] at hx
  have := low x
  have n1 := mt (one x).mp hx.1
  have n2 := mt (two x).mpr hx.2
  omega

/-- Linear families of pairs and triples with at least eleven triples and
triple degree at most three admit thirteen colours, even with missing pairs. -/
theorem degreeThree (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card)
    (cap : ∀ U ∈ Q, U.card ≤ 3) (lo : 11 ≤ count Q 3) (top : ∀ x, degree Q x ≤ 3) :
    Colorable Q := by
  have eq : tri (completion Q) = tri Q := by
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
  apply of_completion
  exact coveredThree (linear_completion lin) (covers_completion Q) (length_completion sz) high
    (by change 11 ≤ (tri (completion Q)).card; rw [eq]; exact lo)
    (fun p => by unfold degree; rw [eq]; exact top p)
end Five
end EFL13M33Three.Outside.Regular.Leaf
