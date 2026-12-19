module
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Core
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18RainCore
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
open Finset LL NineRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 30000
def tableData : Input := ⟨Rain.live,Rain.b,Rain.s⟩

theorem sameRange {f : Input} {cache : ℕ → ℕ} {lo mid hi : ℕ}
    (l : Valid f cache lo mid) (r : Valid f cache mid hi) : Valid f cache lo hi := by
  intro k low high onbit
  by_cases lt : k < mid
  · exact l _ low lt onbit
  exact r _ (by omega) high onbit
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
