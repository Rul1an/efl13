module
public import EFL13.M33Three.QuartetParallelRows
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Lanes
theorem join {n h t a i j k : Nat} {m : Matrix} {rs : Array Row}
    (l : interval n h t m rs a i j=true) (r : interval n h t m rs a j k=true) :
    interval n h t m rs a i k=true := by
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp mem
  by_cases cut : b < j
  · exact List.all_eq_true.mp l b (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  · exact List.all_eq_true.mp r b (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end EFL13M33Three.Triangle.Packed.Lanes
