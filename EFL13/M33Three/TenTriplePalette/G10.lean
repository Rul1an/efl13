module
public import EFL13.M33Three.TenTriplePalette.G10P0
public import EFL13.M33Three.TenTriplePalette.G10P1
public import EFL13.M33Three.TenTriplePalette.G10P2
public import EFL13.M33Three.TenTriplePalette.G10P3
public import EFL13.M33Three.TenTriplePalette.G10P4
public import EFL13.M33Three.TenTriplePalette.G10P5
public import EFL13.M33Three.TenTriplePalette.G10P6

@[expose] public section
namespace EFL13M33Three.TenTriplePalette
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Stars
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def chunksG10 := [dataG10P0,dataG10P1,dataG10P2,dataG10P3,dataG10P4,dataG10P5,dataG10P6]
private theorem cover : (chunksG10.flatten.map Prod.fst) = pairings xsC := by decide +kernel
theorem solveG10 (r : Pairing) (hr : r ∈ pairings xsC) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled (whole (firstA true) (firstB false) r))) 13 := by
  rw [← cover] at hr
  obtain ⟨row,hrow,eq⟩ := List.mem_map.mp hr
  obtain ⟨part,hp,h⟩ := List.mem_flatten.mp hrow
  have audit : chunksG10.all (fun ds => ds.all (check true false)) = true := by
    simp only [chunksG10,List.all_cons,List.all_nil,okG10P0,okG10P1,okG10P2,okG10P3,okG10P4,okG10P5,okG10P6,Bool.and_self]
  exact solve _ _ part (List.all_eq_true.mp audit _ hp) (List.mem_map.mpr ⟨row,h,eq⟩)
end EFL13M33Three.TenTriplePalette
