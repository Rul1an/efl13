module
public import EFL13.M33Three.SixABReserve.Part0
public import EFL13.M33Three.SixABReserve.Part1
public import EFL13.M33Three.SixABReserve.Part2
public import EFL13.M33Three.SixABReserve.Part3
public import EFL13.M33Three.SixABReserve.Part4
public import EFL13.M33Three.SixABReserve.Part5
public import EFL13.M33Three.SixABReserve.Part6
@[expose] public section
namespace EFL13M33Three.SixAB.Reserve
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def allRows := [rows0,rows1,rows2,rows3,rows4,rows5,rows6].flatten
private theorem all_ok : allRows.all (fun e => modelOK e.1 && FreeColour.check (whole e.1) e.2 12) = true := by simp [allRows,block0,block1,block2,block3,block4,block5,block6]
private theorem keys : codes.all (allRows.map Prod.fst).contains = true := by decide +kernel
theorem complete {j : Nat} (hj : j ∈ codes) : modelOK j = true ∧ EFLCritical.Colorable (decoded (whole j)) 12 := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp keys j hj))
  obtain ⟨ok,checked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_ok e he)
  exact eq ▸ And.intro ok (FreeColour.certified checked)
end EFL13M33Three.SixAB.Reserve
