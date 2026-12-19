module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K211
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0x7ffffffffffff
def bits : List ℕ := [(recBits% 12 0x1b1eb0cb07b049c19bf9b49b194894792e92a78f78c76876476074f73d73272f68b68a67c67b6796745b35aa55a55555354e54853553052352151351050750550323e23c098094088079076074),
  (recBits% 12 0x1e43e42e40e3be39e0be09e04e03d23d20d1cd17d14d02c23c17bfebfdbf8bf4b26b20b1fb02afcaf89b79b69af99699599194678b76d76b76a76776175168867a6785c65c25b45a955050e50b),
  (recBits% 13 0xc086027011806402200f0057f6bfa9fd0fd87e5bf29f66fae7d4bea1f4efa47d1be81f3cf9c7cdbe69f32f967cab95dca8e2f71538a1c4ae196fdb7e5bf0df66f9b47da3ad1968c30897ecb084d82660ea85b6),
  0x0,
  0x0,
  (recBits% 11 0x3def3ae6db51582aed58a7d4f29cd36a514568a504a054067da624be9752ca584ac94d2824f49c9312224347a8ed1a2334642584888f1182284488710c1f83e87c0ee1d43586a),
  (recBits% 12 0x19b89ac99d93679178577c77777475975775674a74674574073773368e68c6826736716686656646635c35bd5b95ab5a45a259d59a59455f55e55255154f54954454053852f52251b51a50a4fd),
  (recBits% 12 0x1c1dc1ac10c01c00bfabf7b1db18b13af99c29b59ad9a89a79a59a49a095b95795695595494494393593293178d78677f77e77a77177075b74e73f73a73573172d72c68167666f5c45b859e596),
  (recBits% 12 0x1e4de4ce4be3ce29e23e22e20e1be17e15e10dfedf5d25d22d0fd0cd08d00cfecfccfbcfacf9c21c20c1fc1ec18c14c13c11c0fc0ec0cc08c05c04b17b16afa9a299e99299094093d92b73b736),
  (recBits% 13 0xc06602100f8074026006ffd7fe3fd9fe6fef7f1bf65fa8fd37e93f3df90fc17df3eedf74fb97dc3ec9f62faf7d6be51f26f927c8be3dca4e5071b389dc3ce1c70b3851c26e0f706b829a1ad07681b3cd804939)]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (51 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 2 1 1 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5.K211
