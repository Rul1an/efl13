module
public import EFL13.M33Three.SevenPhysical
public import EFL13.M33Three.FiveBothRoute
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
def sixTypes := FiveBoth.seven.filter (fun k => decide (k.2.2 ≠ 6))

theorem exact_types : sixTypes =
    [(2,4,5),(3,3,5),(3,4,4),(3,4,5),(4,4,4),(4,4,5)] := by decide +kernel

def Rest (Q : Family) :=
  (∀ a, degree Q a ≠ 6) ∧
  (∀ a b, a ≠ b → degree Q a = 5 → degree Q b = 5 →
      ¬ ∃ U ∈ tri Q, a ∈ U ∧ b ∈ U) ∧
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ sixTypes ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

theorem no_six {layer : Layer} (nf : Normal 7 layer) (paint : ∀ s ∈ layer, Solves s)
    {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (no : ¬ Colorable Q) :
    ∀ a, degree Q a ≠ 6 := by
  intro a da
  exact no (physical lin t sz cap da (fun _ ne => SixFour.others lin t sz cap no da ne) nf paint)

theorem reduce {Q : Family} (r : FiveBoth.Rest Q) (none : ∀ a, degree Q a ≠ 6) : Rest Q := by
  obtain ⟨_,few,le,U,m,i,j,k,ij,ik,jk,eq,h,best,small⟩ := r
  exact ⟨none,few,le,U,m,i,j,k,ij,ik,jk,eq,List.mem_filter.mpr ⟨h,decide_eq_true (none k)⟩,best,small⟩
end EFL13M33Three.Seven
