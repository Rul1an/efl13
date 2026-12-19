module
public import EFL13.M33Three.RidgeNineteen
public import EFL13.M33Three.SixFiveEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Ridge
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def left := remaining.filter (fun k => decide (k.2 ≠ (5,6)))

theorem count_left : left.length = 15 := by decide +kernel

def FinalCut (Q : Family) :=
  (∀ a b, degree Q a = 6 → a ≠ b → degree Q b ≤ 4) ∧
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ left ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

theorem cut (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (r : Last.Remainder Q) (no : ¬ Colorable Q) : FinalCut Q := by
  have limit (i j) (di : degree Q i = 6) (ne : i ≠ j) :=
    EFL13M33Three.SixFive.others lin t sz cap no di ne
  obtain ⟨_,le,U,m,i,j,k,ij,ik,jk,eq,h,best,small⟩ := narrow lin t sz cap r no
  refine ⟨limit,le,U,m,i,j,k,ij,ik,jk,eq,List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩,best,small⟩
  intro e
  have d : degree Q j = 5 := congrArg Prod.fst e
  have := limit k j (congrArg Prod.snd e) jk.symm
  omega

theorem suffice (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (cov : Covers Q)
    (pending : FinalCut Q → Colorable Q) : Colorable Q := by
  by_contra no
  exact no (pending (cut lin t sz cap (Last.required lin sz cov cap t no) no))
end EFL13M33Three.Outside.Regular.Ridge
