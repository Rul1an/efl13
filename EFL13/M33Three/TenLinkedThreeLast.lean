module
public import EFL13.M33Three.TenLinkedResidual
public import EFL13.M33Three.ExtraPaletteTriangle

@[expose] public section
namespace EFL13M33Three.LinkedStar
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Triangle

theorem three_physical {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2≤L.card) (cap : ∀ L ∈ Q, L.card≤3)
    {a b : Fin 13} (h : OrderedHubs Q a b) (sum : degree Q a + degree Q b=8)
    (core : List Nat) (paint : ThreeSol core) (σ : Equiv.Perm (Fin 13)) (sa : σ a=0) (sb : σ b=1)
    (pin : permFamily σ (fan Q a ∪ fan Q b)=decoded core) : Colorable Q := by
  apply residual_physical lin t sz cap h core σ sa sb pin
  intro D num
  exact paint D (by omega)
end EFL13M33Three.LinkedStar
