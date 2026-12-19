module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K021
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x1fffff
def bits : List ℕ := [(recBits% 10 0x7f4f2303bfea5962539362f8aa28880f93e0f53a83e0e8340cc2a),
  (recBits% 11 0xdd5b8558676c9492724a443fb79ef258eb1b62cc257daaa550a992fa1b),
  (recBits% 11 0xea2d41a7344682cfb9ab34e66b9f6feb2560abb56a804ff9eb225ea3d0),
  0x0,
  0x0,
  (recBits% 11 0xcf292f2418630a5e8abd55a5e4ac8c117226448879090fa1ee3c077831),
  (recBits% 11 0xde0bbd776b4d5b9fd3be4b485800ffdf8bf0624c397e2f855cab12ea14),
  (recBits% 11 0xea4d07a073a673ce59c73866fcdb79af1dd4b9b706e05beacf59a78cf0),
  0x0,
  0x0,
  (recBits% 10 0x6b18d61d85a153ecf33c4ee3ace839c3c0e4380dc350c02f0b42c),
  (recBits% 10 0x711c1702c02febe6f6ad2b3a925c9665593e2987e1c8621383a0d),
  (recBits% 10 0x7fefebf8fcbdaf5fd2f2fc6c3707c1301bf6f7acaa7a865b95e52),
  (recBits% 11 0xde5bc3766ebdd2b873f67e4fb9f13de7a4ee9d9235febf97e6f65882f5),
  (recBits% 11 0xe9bd25a273fe7acf19b335de4bc576eeb5d3b95722b4565abd3e5fbbc7)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (21 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 0 2 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K021
