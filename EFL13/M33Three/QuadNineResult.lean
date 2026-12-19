module
public import EFL13.M33Three.QuadNineLinear
public import EFL13.M33Three.QuadNinePaint0K1
public import EFL13.M33Three.QuadNinePaint0K2
public import EFL13.M33Three.QuadNinePaint0K4
public import EFL13.M33Three.QuadNinePaint1K1
public import EFL13.M33Three.QuadNinePaint1K2
public import EFL13.M33Three.QuadNinePaint1K4
public import EFL13.M33Three.QuadNinePaint2K1
public import EFL13.M33Three.QuadNinePaint2K2
public import EFL13.M33Three.QuadNinePaint2K4
public import EFL13.M33Three.QuadNinePaint3K1
public import EFL13.M33Three.QuadNinePaint3K2
public import EFL13.M33Three.QuadNinePaint3K4
public import EFL13.M33Three.QuadNinePaint4K1
public import EFL13.M33Three.QuadNinePaint4K2
public import EFL13.M33Three.QuadNinePaint4K4
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem allFive : ∀ t ∈ duo8, RootBank t := by
  intro t h
  simp only [duo8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact rootSquares Paint0K1.done Paint0K2.done Paint0K4.done
  · exact rootSquares Paint1K1.done Paint1K2.done Paint1K4.done
  · exact rootSquares Paint2K1.done Paint2K2.done Paint2K4.done
  · exact rootSquares Paint3K1.done Paint3K2.done Paint3K4.done
  · exact rootSquares Paint4K1.done Paint4K2.done Paint4K4.done

theorem nineBank {Y : Line} (size : Y.card = 9) : Bank Y := bankOfFive size allFive

theorem Quad.anchored {F : Family} {L : Line} (S : Quad F L)
    (zero : (outer F L).card = 0) : Colorable F := S.viaFive zero allFive

/-- Linear families on thirteen points with one four-set and at least eight
triples, each meeting the four-set. Pair coverage is not assumed. -/
theorem anchoredQuad {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (hl : L ∈ Q) (four : L.card = 4)
    (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3) (many : 8 ≤ count Q 3)
    (meet : ∀ M ∈ Q, M.card = 3 → ¬ Disjoint M L) : Colorable Q :=
  linearViaFive allFive sz lin hl four cap many meet
end EFL13M33Three.QuadNine
