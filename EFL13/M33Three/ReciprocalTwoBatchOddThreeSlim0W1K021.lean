module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xffffff
def bits : List ℕ := [(recBits% 11 0x19ace4db6b655f2bcd7726d4ce9851da344648b1151642ae5409b1322604a03b861),
  (recBits% 11 0x1d39a6f1f634c6723643c8690b209d23a1720bf97eafb5f4b2163ac2582ae537a60),
  (recBits% 11 0x1efdddbbaf61eb9d6babf56ea9d4fa6f4ae87cf79ce39b095ca6bcc8926e9db8368),
  0x0,
  0x0,
  (recBits% 11 0x19a8af15dab84d897d1fa3e4748e119a312bc558a915126a4cc979250e21b435068),
  (recBits% 11 0x1c85902bfd7eaf934665cc9922e5dba3736d6d91b02cf59cb3562abe57aae931158),
  (recBits% 11 0x1ee9d9bb2763ec5d83aff5ee93a974ae93d25a471b57baf35de6acd0909201cd377),
  0x0,
  0x0,
  (recBits% 10 0x1bc26859965575374c52e4b12a48d22484741cc721bc6b1a4671986519060),
  (recBits% 10 0x1e6395dd769bfef8bdaf29ba6b9966496e5a8f2398de2f8ba29589544ad20),
  (recBits% 11 0x19bf3364ac89910e81ca3766dedb9b53666c4bd575ae9598b2d64ac457e9a931a28),
  (recBits% 11 0x1d4fa7b4ce98d218d6c2cdb9a533a664ca92d2524848f73adc5b63676c6d85652c3),
  (recBits% 11 0x1edbd97a8f50e9fd23a3744e83d039df3ad49a7f4d696d2990f1ed869b334e67b72)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (24 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w1 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1.K021
