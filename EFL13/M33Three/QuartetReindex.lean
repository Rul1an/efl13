module
public import EFL13.M33Three.QuartetRestricted
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Least.Restricted
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset

/-- Only inclusion is required. The order of potential triples is immaterial. -/
theorem reindexed {core : List Nat} {xs : Array Nat}
    (cover : (potential core).all (fun t => xs.toList.contains t) = true)
    (paint : Colour core xs) : FamilySol 4 core := by
  intro D num sub
  refine paint D num (sub.trans ?_)
  intro X hx
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.contains_iff_mem.mp
    (List.all_eq_true.mp cover _ (List.mem_toFinset.mp hm))))
end EFL13M33Three.Triangle.Packed.Least.Restricted
