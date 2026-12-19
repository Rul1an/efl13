module
public import EFL13.M33Three.Tri344Atlas00
public import EFL13.M33Three.Tri344Atlas01
public import EFL13.M33Three.Tri344Atlas02
public import EFL13.M33Three.Tri344Atlas03
public import EFL13.M33Three.Tri344Atlas04
public import EFL13.M33Three.Tri344Atlas05
public import EFL13.M33Three.Tri344Atlas06
public import EFL13.M33Three.Tri344Atlas07
public import EFL13.M33Three.Tri344Atlas08
public import EFL13.M33Three.Tri344Atlas09
public import EFL13.M33Three.Tri344Atlas10
public import EFL13.M33Three.Tri344Atlas11
public import EFL13.M33Three.Tri344Close
@[expose] public section
namespace EFL13M33Three.Tri344
open NineSplit NineSplit.Rise344 EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem mergeCat {xs ys : Layer} (h : ∀ s ∈ xs, Catalogue7 s) (g : ∀ s ∈ ys, Catalogue7 s) :
    ∀ s ∈ xs ++ ys, Catalogue7 s := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (g t)
theorem catalogue344 : ∀ s ∈ layer7, Catalogue7 s := (mergeCat covers0 (mergeCat covers1 (mergeCat covers2 (mergeCat covers3 (mergeCat covers4 (mergeCat covers5 (mergeCat covers6 (mergeCat covers7 (mergeCat covers8 (mergeCat covers9 (mergeCat covers10 covers11)))))))))))
theorem colour344 {Q : Family} (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 3) :
    Colorable Q := close344 catalogue344 lin t cov sz cap ab ac bc eq ht da db dc

end EFL13M33Three.Tri344
