module
public import EFL13.M33Three.TriFivePartial
public import EFL13.M33Three.TriFiveAtlas
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem onlyExtension (ext : Extension)
    (Q : Finset (Finset (Fin 13)))
    (lin : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (t : (Q.filter (fun L => L.card = 3)).card = 13) :
    ∃ f : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → f L ≠ f M :=
  fromExtension layerOK8 catalogueFive ext Q lin sz cap t

end EFL13M33Three.TriFive
