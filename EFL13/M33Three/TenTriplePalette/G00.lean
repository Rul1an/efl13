module
public import EFL13.M33Three.TenTriplePalette.G00P0
public import EFL13.M33Three.TenTriplePalette.G00P1
public import EFL13.M33Three.TenTriplePalette.G00P2
public import EFL13.M33Three.TenTriplePalette.G00P3
public import EFL13.M33Three.TenTriplePalette.G00P4
public import EFL13.M33Three.TenTriplePalette.G00P5
public import EFL13.M33Three.TenTriplePalette.G00P6

@[expose] public section
namespace EFL13M33Three.TenTriplePalette
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Stars
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def chunksG00 := [dataG00P0,dataG00P1,dataG00P2,dataG00P3,dataG00P4,dataG00P5,dataG00P6]
private theorem cover : (chunksG00.flatten.map Prod.fst) = pairings xsC := by decide +kernel
theorem solveG00 (r : Pairing) (hr : r ∈ pairings xsC) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA false) (firstB false) r))) 13 := by
  rw [← cover] at hr
  obtain ⟨row,hrow,eq⟩ := List.mem_map.mp hr
  obtain ⟨part,hp,h⟩ := List.mem_flatten.mp hrow
  have audit : chunksG00.all (fun ds => ds.all (check false false)) = true := by
    simp only [chunksG00,List.all_cons,List.all_nil,okG00P0,okG00P1,okG00P2,okG00P3,okG00P4,okG00P5,okG00P6,Bool.and_self]
  exact solve _ _ part (List.all_eq_true.mp audit _ hp) (List.mem_map.mpr ⟨row,h,eq⟩)
end EFL13M33Three.TenTriplePalette
