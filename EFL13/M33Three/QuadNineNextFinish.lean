module
public import EFL13.M33Three.QuadNineShift135Use
public import EFL13.M33Three.QuadNineShift567Use
public import EFL13.M33Three.QuadNineShift156Use
public import EFL13.M33Three.QuadNineShift056Use
public import EFL13.M33Three.QuadNineNextDense
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
open Stripe3.Two.Next
set_option maxHeartbeats 6400000
set_option maxRecDepth 16384
theorem readyThree : CompleteThree := by
  intro G h
  simp only [types3,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact X056.covered
  · exact X135.covered
  · exact X156.covered
  · exact X567.covered

theorem Quad.eighteenThree {F : Family} {L : Line} (S : Quad F L)
    (total : count F 3 = 18) (n : (outer F L).card = 3) : Colorable F :=
  S.shortThree total n readyThree

theorem fifteenIncident {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 15 + (outer Q L).card ≤ count Q 3) (few : (outer Q L).card ≤ 4)
    (upper : count Q 3 ≤ 19) : Colorable Q :=
  packedCompletion sz lin hl four cap many few upper readyThree

theorem eighteenAtMostThree {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 18 ≤ count Q 3) (few : (outer Q L).card ≤ 3) : Colorable Q := by
  by_cases many19 : 19 ≤ count Q 3
  · exact atMostThree sz lin hl four cap many19 few
  exact fifteenIncident sz lin hl four cap (by omega) (by omega) (by omega)

theorem Quad.remainingMedium {F : Family} {L : Line} (S : Quad F L)
    (many : 17 ≤ count F 3) (upper : count F 3 ≤ 19) :
    Colorable F ∨ (count F 3 ≤ 14 + (outer F L).card ∧ (outer F L).card ≤ 7 ∧
      (count F 3 = 19 → (outer F L).card ≤ 6) ∧ Crossing F L ∧ (LowAnchor F L ∨ Hub F L)) :=
  S.medium readyThree many upper
end EFL13M33Three.QuadNine
