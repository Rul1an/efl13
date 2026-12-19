module
public meta import EFL13.M33Three.TenDecoder
public import EFL13.M33Three.QuartetStream

@[expose] public section
namespace EFL13M33Three.TenQuartet33R02P1160
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core := [7, 385, 770, 1160, 3073, 6146]
def xs : Array Nat := #[644, 2180, 4228, 1284, 2308, 4356, 1540, 2564, 4612, 5124, 2312, 4616, 2320, 4624, 2336, 4640, 2368, 4672, 2688, 4736, 5376, 5632]
theorem coverage : decoded xs.toList=decoded [644, 1284, 1540, 2180, 2308, 2312, 2320, 2336, 2368, 2564, 2688, 4228, 4356, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5376, 5632] := by decide +kernel
tenGrid 0 0x2c015009402a024809409102482420910904242280920450218122089042824211108284 0x6dc09dd5d632d6bd336ddd 0xddd58a7d5dd7ad35ad3d33 0x4ad5cdd8dd5cddd43d766d 0xdd66cdddd3d0d3dddb2dac 0x4bdadda5dd5d5dd4db586d 0x7dd5dd2d96dddd05d45cdb 0xdd4addd55da20d05d75dad 0xd9d069db95739d24465d4c 0xaad3dd957d5d5dd47bdda4 0xddc0d918add1dd25dcdcad 0xdd5c6dd35d35d526dbc3d2 0xdabddd78add348228cdddc 0xcbaad9cc9cccbcccaaccc9 0xd94dd9cbd5dd973add5d6a 0xd9ddd9dd4d3ddd15dd533d 0xa66d9d4dddd8d44662ddd 0xddd669159dddddd44c59bc 0xd2dadd75b6a0d27dd4dca2 0xd9da84cddda5d7dcdda4bd 0xda5d2dd8d5daadb58b7ddd 0xd24669d675ddd2653d5d66 0xdaddd4d3b53d5db99bdd33 0x9ad583ddd9b53d0d04d6bd 0xd9c6d9ddd7bddd076d50d2 0x49d7c96dd7d3dddd6b6d37 0xdd33dd930550add44b76ad 0x70dad1ddd7a2d33ddcddbc 0xbdd0d1cb9ad2daddd7746c 0xaddd7ddd95daddd5d3396d 0x29dd6d72dda9d7a43abdd4 0x6607d138d6dddd448cd8d6 0xdb4d64ddddd24dd5cb43b3 0xddddddddb6dd8d3ddddddd 0xdddddddddd7ddd2ddd59dd
end EFL13M33Three.TenQuartet33R02P1160
