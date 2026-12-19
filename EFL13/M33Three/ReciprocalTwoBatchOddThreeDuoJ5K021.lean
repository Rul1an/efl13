module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K021
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 72, 5, 20, 24, 34, 66, 132, 160, 192, 257, 258, 3, 17, 68, 18, 33, 36, 48, 80, 129, 136, 10, 65, 130]
def live : ℕ := 0xfffff
def bits : List ℕ := [(recBits% 11 0x183a9fd392704da999309f23e27bcf61e53c05cc760e30640c01582a),
  (recBits% 11 0x1aef5c6b75659a53362945184505209ba0636c61862774d29a12f9e2),
  (recBits% 11 0x1c4387af35e4bc375aeadd3b9971ee35c4b6f6d62ec5b8a707209398),
  0x0,
  0x0,
  (recBits% 11 0x199f059d231f628c4d3ca764ea5e4bc16c2d65a8750e11ba0e81b828),
  (recBits% 11 0x1adf5b6b54d79a734264cc798b07a0d41874ae7d8eb1061c9f135168),
  (recBits% 11 0x1c578ab13e26c4b78aefdddbb174ae2dbfb7b6e6dc5b6b695c2b656b),
  0x0,
  0x0,
  (recBits% 9 0x1bbddae36db4bb9dae67237dbcdc1d8e06a34198bc5c2c),
  (recBits% 10 0x1e73159fa7d9ee7a9765a966587c1ed7ade35ed745c9705bd6e),
  (recBits% 11 0x199108e0cc11820ea5d3b9d734c798e31a6249cd37a654c898d31260),
  (recBits% 11 0x1ae75a6b44d59a331a2fc588ab15226c4c83705dd53a874ce89cf30f),
  (recBits% 11 0x1c49882f7de0baf746e6dc9b836eebad72acd5926b4d499d32a2bb9b)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (20 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w5 8 p5 0 2 1 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K021
