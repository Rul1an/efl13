module
public import EFL13.M33Three.RidgePick
public import EFL13.M33Three.DoubleSixEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Ridge
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def remaining := types.filter (fun k => decide (k.2 ≠ (6,6)))

theorem size : remaining.length = 19 := by decide +kernel

def Narrow (Q : Family) :=
  (∀ a b, degree Q a = 6 → degree Q b = 6 → a = b) ∧
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ remaining ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

theorem narrow (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (r : Last.Remainder Q) (no : ¬ Colorable Q) : Narrow Q := by
  have unique (u v) (du : degree Q u = 6) (dv : degree Q v = 6) : u = v := by
    by_contra ne
    exact no (EFL13M33Three.DoubleSix.colour lin t sz cap ne du dv)
  obtain ⟨le,U,m,i,j,k,ij,ik,jk,eq,h,best,small⟩ := restrict lin t r
  refine ⟨unique,le,U,m,i,j,k,ij,ik,jk,eq,List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩,best,small⟩
  intro e
  exact jk (unique _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
end EFL13M33Three.Outside.Regular.Ridge
