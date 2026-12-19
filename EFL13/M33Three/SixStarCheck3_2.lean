module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.SixStarData
@[expose] public section
namespace SixTripleStar
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem h3_2 : b3_2.all (parentOK t4 3) = true := by
  rw [← fastParent_eq]
  decide +kernel
end SixTripleStar
