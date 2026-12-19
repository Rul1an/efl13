module
public meta import RecSquare
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Load
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 100000
def store8 (k : ℕ) : ℕ := (if k < 768 then (if k < 756 then (if k < 754 then (recSquare% 114 255 0x1e842f8615bbaebf77d7ea2dfdeeff1beefc00735bdefb70155614f0567eec3fc161a213272b001e5f4248a043237) else (recSquare% 114 255 0x814fde353da16ebfefe7e5dfb5dfb17a5edff79e1e7818d380dfb8e7fa03394d5809316072b6f8618040658bc508)) else (if k < 758 then (recSquare% 114 255 0xd9fb3df1edbff0c2be23f260807bd53ede86fe8797d4dcda389483f83fdffeef1f8522016380a04c185821708fc5) else (if k < 764 then (recSquare% 114 255 0x19b6f40fdfefdb0ed762de8168125ebb4794ecf1e9daef7a6570fffdbf17c2c37e51aa0202b00a46c12848e71a8c1) else (recSquare% 114 255 0x16425ebc0d6fd6f199b40536bfe340fdb2ffb68effb4e7ffddfd1eb5d85281f2e22600a19047d57180b2ce8542065)))) else (if k < 784 then (if k < 773 then (recSquare% 114 255 0x5de3be7fdf07bbf8e0906ff9773c6bd47bfdc8b7e050f38f5f7c26afe243e81e59a017c88b2c47800124912a0602) else (recSquare% 114 255 0x1747ffab57f18676fb140d169fe1d6f7f7c3c05c7cbf772f5c0f2abfbb9acc2657a54001817c602126e2030f23001)) else (if k < 796 then (recSquare% 114 255 0x433613ca05ff77dea7fbefa07d6f77cbcdbf3f7ebf801d3c9dfac8055ef9c3fc0340bc84d88e90fc010c7005003e) else (if k < 804 then (recSquare% 114 255 0x1bcc412dea4608c557cc0b35bb3ed61ad8c1b102151336f2ff3967073d77f3e5800208258610100820cb820c0a39) else (recSquare% 114 255 0x5de3b92d996fffe8e0d06bf9e6fbbb77fc3dc8ed6b92f2d7ebf11d0d85df417c53e00b4bf3c46712006332000a0d)))))
theorem cache8Part0 : PairCache.Valid inp store8 752 805 := PairCache.rangeOK (by decide +kernel)
theorem cache8 : PairCache.Valid inp store8 752 805 := cache8Part0
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Saved
