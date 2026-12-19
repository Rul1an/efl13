module
public import EFL13.M33Three.TenTriplePalette.G01P0
public import EFL13.M33Three.TenTriplePalette.G01P1
public import EFL13.M33Three.TenTriplePalette.G01P2
public import EFL13.M33Three.TenTriplePalette.G01P3
public import EFL13.M33Three.TenTriplePalette.G01P4
public import EFL13.M33Three.TenTriplePalette.G01P5
public import EFL13.M33Three.TenTriplePalette.G01P6

@[expose] public section
namespace EFL13M33Three.TenTriplePalette
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Stars
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def chunksG01 := [dataG01P0,dataG01P1,dataG01P2,dataG01P3,dataG01P4,dataG01P5,dataG01P6]
private theorem cover : (chunksG01.flatten.map Prod.fst) = pairings xsC := by decide +kernel
theorem solveG01 (r : Pairing) (hr : r ∈ pairings xsC) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA false) (firstB true) r))) 13 := by
  rw [← cover] at hr
  obtain ⟨row,hrow,eq⟩ := List.mem_map.mp hr
  obtain ⟨part,hp,h⟩ := List.mem_flatten.mp hrow
  have audit : chunksG01.all (fun ds => ds.all (check false true)) = true := by
    simp only [chunksG01,List.all_cons,List.all_nil,okG01P0,okG01P1,okG01P2,okG01P3,okG01P4,okG01P5,okG01P6,Bool.and_self]
  exact solve _ _ part (List.all_eq_true.mp audit _ hp) (List.mem_map.mpr ⟨row,h,eq⟩)
end EFL13M33Three.TenTriplePalette
