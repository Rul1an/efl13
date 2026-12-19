module
public import EFL13.M33Three.ReciprocalSixFinish
public import EFL13.M33Three.ReciprocalSixAll
public import EFL13.M33Three.ReciprocalSevenClosed
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook
open EFL13Geometry EFL13Completion QuadNine.Walk10
set_option maxHeartbeats 4800000

theorem sixClosed {Q : Family} (lin : EFL13Geometry.Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18)
    (low : ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3) (size : (upper18 Q).card = 6)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ))
    (n : (Six.double Q).card = 15) : Colorable Q :=
  Six.finish Six.allDone lin sz cap t low size shape n

theorem narrowClosed : Small54 := by
  intro Q space cap t pivot low shape
  rcases shape with ⟨size,two⟩|⟨size,hit,n⟩
  · exact sevenClosed space.linear space.size cap t pivot low size two
  exact sixClosed space.linear space.size cap t low size hit n

theorem onlyPanels {Q : Family} (panels : NinePanels)
    (lin : EFL13Geometry.Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) : Colorable Q :=
  fromNine54 panels narrowClosed lin sz cap t
end EFL13M33Three.Outside.SmallBook
