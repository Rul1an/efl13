module
public import EFL13.M33Three.PairSnel
@[expose] public section
namespace EFLPairDerivation
open EFLPaintedLeaf
theorem leaf_rev {ms gs b} (small : bounded ms = true) (cert : accepts ms gs b = true) :
    Done ms.reverse := by
  apply Done.leaf (gs := gs) (b := b)
  · simpa only [bounded,List.all_reverse] using small
  · simpa only [accepts,List.all_reverse] using cert
end EFLPairDerivation
