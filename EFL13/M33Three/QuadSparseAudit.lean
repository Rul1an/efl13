module
public import EFL13.M33Three.QuadSparseRows
public import EFL13.M33Three.QuadScoreRow42
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13M33Three EFL13Geometry EFL13Completion EFL13M33Stars

theorem through_48_two_quads {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 48) (two : count Q 4 = 2) (away : CoreSol (decoded [15,480]))
    (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Sparse.targets 4, CoreSol (decoded r)) : Colorable Q :=
  sparse_by_lines 3 (by decide) sz cap lin cov (by omega) two away large small

theorem through_54_two_quads {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 54) (two : count Q 4 = 2) (away : CoreSol (decoded [15,480]))
    (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Sparse.targets 3, CoreSol (decoded r)) : Colorable Q :=
  sparse_by_lines 2 (by decide) sz cap lin cov (by omega) two away large small

theorem through_56_two_quads {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 56) (two : count Q 4 = 2) (away : CoreSol (decoded [15,480]))
    (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Sparse.targets 2, CoreSol (decoded r)) : Colorable Q :=
  sparse_by_lines 1 (by decide) sz cap lin cov (by omega) two away large small
end EFLTwoQuadTypes.Actual
