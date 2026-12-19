module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P56.Core

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ps224 : List Plan := [plan [7, 9, 10, 12, 17, 18, 20, 33, 34, 36, 56, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384, 516, 520, 528, 544, 576, 640, 768, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1537, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3074, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4610, 5120, 6145] 36 11237095122347028737383864211571157103331442454100976466830135680642895831438004 19327142364209746252525863117420378160225744]
theorem ps224_ok : ps224.all (valid core xs)=true := valids_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P56
