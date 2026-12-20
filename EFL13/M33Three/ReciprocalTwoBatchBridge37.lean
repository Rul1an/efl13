module
public import EFL13.M33Three.ReciprocalTwoBatchThreeProfiles
public import EFL13.M33Three.Profile17Pass
public import EFL13.M33Three.QuadNineSevenUp
@[expose] public section
namespace Erdos19.ViaFirstOdd
open EFL13Geometry EFL13Completion EFL13M33Three Finset
open EFL13M33Three.QuadNine.Walk10
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def first : Selective.Row := (37,18,18,1,0)
def rest37 := Selective.otherRows.tail
set_option synthInstance.maxSize 4096 in
theorem split : Selective.otherRows = first :: rest37 ∧ rest37.length = 14 ∧ rest37.Nodup ∧
    first ∉ rest37 ∧ first ∉ Profile17Pass.pending := by
  unfold rest37 Profile17Pass.pending
  rw [Selective.exactFifteen.1]
  simp only [List.tail_cons]
  decide +kernel

def stat (Q : Family) : Selective.Row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)

theorem at37 (six : QuadNine.SixMass) (five : QuadNine.CoversRemaining) {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5) (m : stat Q = first) : Colorable Q := by
  have mem : stat Q ∈ Profile17Pass.prior := by
    rw [m]; decide +kernel
  rcases Profile17Pass.advance five six
    (fun S n => S.allSeven n) sz lin cov cap mem with ok|kept
  · exact ok
  have bad : stat Q ∈ Profile17Pass.pending := kept
  rw [m] at bad
  exact (split.2.2.2.2 bad).elim

end Erdos19.ViaFirstOdd
