module
public meta import EFL13.M33Three.TenDecoder
public import EFL13.M33Three.QuartetStream

@[expose] public section
namespace EFL13M33Three.TenQuartet33R03P28
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core := [7, 28, 385, 1538, 3073, 6146]
def xs : Array Nat := #[100, 644, 1156, 2180, 4228, 772, 1284, 2308, 4356, 2564, 4612, 5124, 104, 4616, 112, 4624, 4640, 4672, 2688, 4736, 5248, 2816, 4864, 5376]
theorem coverage : decoded xs.toList=decoded [100, 104, 112, 644, 772, 1156, 1284, 2180, 2308, 2564, 2688, 2816, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5124, 5248, 5376] := by decide +kernel
tenGrid 0 0xa804c016014809402a0248122090801c2410068a02481140910448214106090844421210508064 0x49d4dddddd5b8ddd75dd31cd 0xdd06c25ddbbdddddaadd41d6 0xddd02d5d9ddb5d7dc5ddddcd 0xdd0d4a5dddb75d4dd4d4dddd 0xdd10dcd49dbd7dd8d55839d2 0x4d61ddd59ddd5db43da86dd2 0xd650ddddd057d7bddddd44d2 0x995dcdd77d37dd49d648dddd 0xd93dcd6dddd7d77cd4d4d16d 0xd93ad66bdddd8d78dc6dd4cd 0x54ddc57ddddd5dadcd5d34c0 0x5c4d3cd8ddddd0dd4d0acc1 0x8d68d1dddd0d6ddc5ddddcd 0xdaddcdddd3ad9dd3d38d697 0xdb0dca6dada0dddadda8d66d 0x9d64dcddddbdd8bdcc4d6dd2 0xadd4ddd5abbd5d7dd2bddddd 0xd704d0dcdd77dd5d7498dddd 0xdd444d6d52dd5d0dd06dd59d 0xd34d595ddbddd78d4ddb6d9 0x96d9d44d5da0ddd3d446d5dd 0x433dddddd7bdddbdddd461cd 0x94310cdd35d7d479c5dd953d 0xd5d4ca7b55adb5dd4aad7775 0x557d0dddd5dd7668d2ddadda 0xdd30ddd36d505dddd5dd3d3d 0x6304d07dddbdadbddcad3d31 0xdd4dcc879dddd9d3c5dd7d72 0x3ddacad2ddddd7dccddd7447 0xdd407cdbd0dd5208dd603ddd 0x2d0ddd8d9bddd7d3dd9d7467 0xd6d9dcb5ddad8d3dccd6a6d2 0x2b0d75d4ddd08d3dd63b75dd 0xcc5cbbcdddd0ddb8dddbbdbb 0x3d9ddc7592d7a7ddc5dda32d 0xddd0dd5ddddbddddcd9ddd9d 0xdddddd5dddd7ad4ddddddddd 0xddddddccdada9ddbddb685bd 0xdddd0dddddddddd3ddddd5d7 0xdd6dddd51ddd5ddddddddd92 0xdddddd6dddd7ddddbdddd1dd 0x8dddddcdddd9ddbddddddddd 0xddd0ddddd04dddd9dddddd7d 0xdd0dddddada0ddd9dddddd61 0xddddddd5dbdddd7dddddd1dd 0xddd5dddcddd9bdd6dddddda9 0xddd1dddd3dddddd9dddddd7d 0xdddddddbdaddddd2dddddd7d
end EFL13M33Three.TenQuartet33R03P28
