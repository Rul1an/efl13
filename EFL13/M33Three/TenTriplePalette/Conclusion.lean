module
public import EFL13.M33Three.TenTriplePalette.G00
public import EFL13.M33Three.TenTriplePalette.G01
public import EFL13.M33Three.TenTriplePalette.G10
public import EFL13.M33Three.TenTriplePalette.G11

@[expose] public section
namespace EFL13M33Three.TenTriplePalette
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Stars
theorem all_coloured (a b : Bool) (r : Pairing) (hr : r ∈ pairings xsC) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA a) (firstB b) r))) 13 := by
  cases a <;> cases b
  · exact solveG00 r hr
  · exact solveG01 r hr
  · exact solveG10 r hr
  · exact solveG11 r hr
end EFL13M33Three.TenTriplePalette
