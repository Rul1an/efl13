module
public import EFL13.M33Three.ReciprocalTwoBatchReuse24
public import EFL13.M33Three.ReciprocalTwoBatchBridge37
public import EFL13.M33Three.ReciprocalTwoBatchOddEven
@[expose] public section
namespace Erdos19.ViaFirstOdd
open EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Three.QuadNine
open EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 6000000

theorem solveList (five : QuadNine.CoversRemaining)
    (fortyFour : Last44) (panels : SixSwapPanels) (odd : StillNeeded)
    {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5) (mem : stat Q ∈ Selective.otherRows) : Colorable Q := by
  rw [Erdos19.ViaFirstOdd.split.1,List.mem_cons] at mem
  rcases mem with m|m
  · exact at37 QuadNine.sixMassReady five sz lin cov cap m
  have large : SharedBanks := ⟨odd.four,odd.five,reuse24 odd.six⟩
  exact after37 fortyFour panels (bankRoute large (smallBanks odd.two odd.three)) sz lin cov cap m

end Erdos19.ViaFirstOdd
