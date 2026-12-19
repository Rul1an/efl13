module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Flow
public import EFL13.M33Three.ReciprocalTwoBatchLongPairGlue
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Tiles
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY10.Seed
open LL NineRows
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option Elab.async false
theorem seed0 : PairClosure.Marks 92 Tiles.xs0 (recBits% 13 0x7ff1fa4ee5769fa21cc4e2b71372dd957c8d644721d8b4c58e15f0317fdbfd5fe2f797a0bcede72e85741ba05cf6e09686b2658b2c53458a29513e84942191848aa2e114489b44aa239113885c3a20b30307cfbde1c66e2b70434519e8cb764c3169878ae65661a28cf85d02e212e49603451a007443a01c80e006cc3641b00d706a034019f0ce866c32e1940c9864831c1820c005f42f21750ba05c82e20bc05d02500c005d) := PairClosure.hintOK (hints := [1026,4612,12292,7684,14340,3332,14386,1284,11012,14337,11524,2308,9220,8708,9988,14383,1025,4100,8964,12036,12071,17156,22532,20484,16388,16900,21039,17967,15876,16704,20037,16445,17473,17730,16960]) (by decide +kernel)
theorem seed : PairClosure.Marks wide.length Tiles.xs Flow.z0 := by
  rw [wideSize]
  exact seed0

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY10.Seed
