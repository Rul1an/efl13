module
public meta import RecSquare
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Load
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 100000
def store6 (_k : ℕ) : ℕ := (recSquare% 90 247 0x1c694b6d83dca822d06f7f5cfdd71fd222d3410401e9fc7fbfc60dbffeddff6812290ce01000021785f2d)
theorem cache6Part0 : PairCache.Valid inp store6 1122 1123 := PairCache.rangeOK (by decide +kernel)
theorem cache6 : PairCache.Valid inp store6 1122 1123 := cache6Part0
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Saved
