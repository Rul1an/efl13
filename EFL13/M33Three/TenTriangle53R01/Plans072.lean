module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenTriangle53R01.Core

@[expose] public section
namespace EFL13M33Three.TenTriangle53R01
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ps72 : List Plan := [plan baseLines 113 1421491156404279785334705213895811320983593913675632231356069298241021830259 8519907125674057066536121179199381358867926677235271222156164024796880123791139049633448190166269883522379886098619788379968781214858444]
theorem ps72_ok : ps72.all (valid core xs)=true := valids_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle53R01
