module
public meta import EFL13.M33Three.TenDecoder
public import EFL13.M33Three.QuartetStream

@[expose] public section
namespace EFL13M33Three.TenQuartet33R00P2568
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core := [7, 97, 385, 1538, 2568, 6146]
def xs : Array Nat := #[28, 164, 292, 196, 324, 4612, 3076, 5124, 56, 88, 152, 280, 1048, 4120, 5128, 4624, 3088, 5136]
theorem coverage : decoded xs.toList=decoded [28, 56, 88, 152, 164, 196, 280, 292, 324, 1048, 3076, 3088, 4120, 4612, 4624, 5124, 5128, 5136] := by decide +kernel
tenGrid 0 0x2820c10908502203041808c02600b0038a023012408144062049014801c 0x1dd5ddddadd753d3d4 0xddd515ddddddb3dd99 0xd2c2cdccccbdccbbcc 0x7dddb87bdddabd626d 0xddd5dd1dddd77d5d12 0xdd75ddd7cdadb3d3dc 0xdd13bdd1bdadb3a51d 0xdd55d1cdddacdd5ddc 0x2ddd21dddd448d27d9 0x9dd5ddd7add4ba5ddd 0xdd4598d9d9ddd5572d 0xd85dd7bdddadbddddd 0xad75dd4daddd4dd31c 0xddd5dddcddd1a5d3dd 0xa8bdd4ddad87d62d51 0xda3adddd3bd4dda3dc 0xd1a8ddd1cb3dd821dd 0xdd7bd1d4ada7dd7d7a 0x8ddda51dddd738d1dd 0xb1bd10d0009bd592d4 0xb99ad1dddd77dd53d9 0x5d7dbdbddda4b5ad2c 0x1b75bd4cdd774ddddc 0x2cdcccccccccdbccac 0x5dddd14dddd4d3d2dc 0x1dddd44ddb4ddd23d9 0xd67d51dddbddd3526d 0xc6ddbd4dc4dd4dd424 0xdd55dd7bdb47d5dd2d 0xbd7d4dddaaa7dd226a 0xb6bddddddadba3d29c 0xddd5db4dd4d992d2dd 0xdddabdbdcbaab052dd 0xbd75d1bdbb74d34ddd 0xa6ddddaddbadddd264 0xad7dd8addd77d5c3bc 0x5c8ddcccccdb4bbddd 0xdb7ddd2ddddddd5ddd 0xdd7ddd4dddadddd3dd 0xdadbddddddddd5d332 0xddb7dddd9dd4cddd0d 0xd2ddddddddddbd5ddc 0xd2ddcdddddbd3cbcdd 0xd2ddcdddddbd3dcbdd 0xddda1dd2ddd2bddd5d 0xddd4ddddd3d7cddddd 0xd075dd4daddd4dd31d 0xc6dddddd2dddacddcd 0xd1d8ddd5dd3ddd2ddd 0xd1daddd5ddddd8dddd 0xd9dddddddd7ddd5dda 0xd0bddd4dddddd3dddd 0xd6d5ddd7dddddddccd 0xd6ddddcdddddd3526d 0xd6ddddd8dddd03dd1d 0xd6bdddd2dddddddd9d 0xd2dbddddd1dd6ccdcd 0xd2dddddddd5ddcddbd 0xd5d2ddddddddddbdd6 0xd3dddd9dddbdddcddd 0xd7d2dd0ddd3db1dddd 0xd1d2dd0add8ddd8d0d
end EFL13M33Three.TenQuartet33R00P2568
