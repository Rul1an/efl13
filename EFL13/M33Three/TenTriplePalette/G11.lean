module
public import EFL13.M33Three.TenTriplePalette.G11P0
public import EFL13.M33Three.TenTriplePalette.G11P1
public import EFL13.M33Three.TenTriplePalette.G11P2
public import EFL13.M33Three.TenTriplePalette.G11P3
public import EFL13.M33Three.TenTriplePalette.G11P4
public import EFL13.M33Three.TenTriplePalette.G11P5
public import EFL13.M33Three.TenTriplePalette.G11P6

@[expose] public section
namespace EFL13M33Three.TenTriplePalette
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Stars
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def chunksG11 := [dataG11P0,dataG11P1,dataG11P2,dataG11P3,dataG11P4,dataG11P5,dataG11P6]
private theorem cover : (chunksG11.flatten.map Prod.fst) = pairings xsC := by decide +kernel
theorem solveG11 (r : Pairing) (hr : r ∈ pairings xsC) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA true) (firstB true) r))) 13 := by
  rw [← cover] at hr
  obtain ⟨row,hrow,eq⟩ := List.mem_map.mp hr
  obtain ⟨part,hp,h⟩ := List.mem_flatten.mp hrow
  have audit : chunksG11.all (fun ds => ds.all (check true true)) = true := by
    simp only [chunksG11,List.all_cons,List.all_nil,okG11P0,okG11P1,okG11P2,okG11P3,okG11P4,okG11P5,okG11P6,Bool.and_self]
  exact solve _ _ part (List.all_eq_true.mp audit _ hp) (List.mem_map.mpr ⟨row,h,eq⟩)
end EFL13M33Three.TenTriplePalette
