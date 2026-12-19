module
public import EFL13.M33Three.TriFiveAtlas00
public import EFL13.M33Three.TriFiveAtlas01
public import EFL13.M33Three.TriFiveAtlas02
public import EFL13.M33Three.TriFiveAtlas03
public import EFL13.M33Three.TriFiveAtlas04
public import EFL13.M33Three.TriFiveAtlas05
public import EFL13.M33Three.TriFiveAtlas06
public import EFL13.M33Three.TriFiveAtlas07
public import EFL13.M33Three.TriFiveAtlas08
public import EFL13.M33Three.TriFiveAtlas09
public import EFL13.M33Three.TriFiveAtlas10
public import EFL13.M33Three.TriFiveCore
public import EFL13.M33Three.TriFiveLayer8
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem mergeCat {xs ys : Layer} (h : ∀ s ∈ xs, Catalogue8 s) (g : ∀ s ∈ ys, Catalogue8 s) :
    ∀ s ∈ xs ++ ys, Catalogue8 s := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (g t)
theorem catalogueFive : ∀ s ∈ layer8, Catalogue8 s := (mergeCat covers0 (mergeCat covers1 (mergeCat covers2 (mergeCat covers3 (mergeCat covers4 (mergeCat covers5 (mergeCat covers6 (mergeCat covers7 (mergeCat covers8 (mergeCat covers9 covers10))))))))))
theorem kernelFive {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 5) (sm : degree Q b + degree Q c = 6)
    (db : 3 ≤ degree Q b) (dc : 2 ≤ degree Q c) :
    ∃ f : Line → Fin 13, (∀ L ∈ core Q T, (f L).val < 9) ∧ Proper (core Q T) f :=
  coreFive layerOK8 catalogueFive lin t sz cap ab ac bc eq ht da sm db dc

end EFL13M33Three.TriFive
