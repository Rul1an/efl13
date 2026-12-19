module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3RainCore
public import EFL13.M33Three.ReciprocalTwoBatchLongPairCache
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 100000
def inp : PairCache.Input := ⟨Rain.live,fun k => tail 114 255 (Rain.b k) (Rain.s k)⟩
theorem limit {k : ℕ} (h : inp.live k = true) : k < 805 := Rain.liveBound h
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Saved
