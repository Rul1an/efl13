module
public import EFL13.M33Three.QuadNineCoreSeven
public import EFL13.M33Three.QuadNineCoreMass
public import EFL13.M33Three.QuadNineCoreLocal
public import EFL13.M33Three.QuadNineCoreConnected
public import EFL13.M33Three.QuadNineCoreExcess
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Core14
open EFL13Geometry EFL13Completion EFLFan Finset EFLF3
set_option maxHeartbeats 4800000
variable {Q S : Family} {H : Line}

/-- Fourteen triples with minimum degree three admit a seven-colouring
by successively removing a triple with at most six remaining neighbours. -/
theorem peel14 (lin : Linear Q) (t : (tri Q).card = 14) (low : ∀ p, 3 ≤ degree Q p) :
    Degenerate 6 (tri Q) := by
  intro S sub non
  by_contra! no
  have sz (M) (m : M ∈ S) : M.card = 3 := (mem_filter.mp (sub m)).2
  have linS : Linear S := by
    intro M m N n ne
    exact lin M (mem_filter.mp (sub m)).1 N (mem_filter.mp (sub n)).1 ne
  have large (M) (m : M ∈ S) : 10 ≤ ∑ p ∈ M, (atPt S p).card :=
    enoughNeighbours m (sz _ m) (no _ m)
  let H : Line := univ.filter (fun p => 4 ≤ (atPt S p).card)
  have high (p) : p ∈ H ↔ 4 ≤ (atPt S p).card := by simp [H]
  obtain ⟨le,small,exactDeg⟩ := excess sub t low high
  obtain ⟨three,lo⟩ := localShape S H linS sz non large high le small
  have top (p) (hp : p ∈ H) : degree Q p = 4 := by simpa [hp] using exactDeg three p
  have full (p) : (atPt S p).card = 0 ∨ (atPt S p).card = degree Q p := by
    by_cases h : p ∈ H
    · right
      rw [top p h]
      have := (high p).mp h
      have := small p h
      omega
    rw [exactDeg three p,ite_eq_right h]
    exact lo p h
  have eq := connected lin sub non low full
  subst S
  exact overfull t large high three top

theorem fourteen (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 14)
    (low : ∀ p, 3 ≤ degree Q p) : Colorable Q :=
  seven lin sz cap low (peel14 lin t low)

theorem lowOfFailure (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 14)
    (fail : ¬ Colorable Q) : ∃ p, degree Q p ≤ 2 := by
  by_contra! h
  exact fail (fourteen lin sz cap t h)

end EFL13M33Three.Outside.Regular.Core14
