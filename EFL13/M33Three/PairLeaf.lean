module
public import EFL13.M33Three.PairChoices
public import EFL13.M33Three.Roots2930
@[expose] public section

namespace EFL13M33Three
open EFL13Geometry EFLMask EFLTree EFLTwoFivesTwoQuads

theorem pair_leaf (S : Family) (ms active : List Nat) (classes : List (List Nat))
    (mask_eq : S.image EFLMask.mask = ms.toFinset)
    (dom : (rootActive ms).all active.contains = true)
    (pal : EFLFastCheck.leafOK active classes = true) : CoreSol S := by
  apply geometric_core S ms mask_eq
  intro Q lin size req big
  apply of_root_domain Q lin size ms active req big dom
  intro F linear contained
  exact EFLFastCheck.leaf_sound linear contained pal

end EFL13M33Three
