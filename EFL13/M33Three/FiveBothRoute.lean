module
public import EFL13.M33Three.FiveBothFrame
public import EFL13.M33Three.FourResidual
public import EFL13.M33Three.RidgeTwelve

@[expose] public section
namespace EFL13M33Three.FiveBoth
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular TenTwo DoubleSix TenLinkedGrowth Finset

def AllBooks := ∀ s ∈ layer5_4,
  ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ FourSpare.Solve 4 ms (ExtraPalette.potential ms)

theorem colour (books : AllBooks) {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 5) (db : degree Q b = 5)
    (join : ∃ T ∈ tri Q, a ∈ T ∧ b ∈ T) : Colorable Q := by
  have h : OrderedHubs Q a b := ⟨ab,join,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normBoth lin t h da db
  obtain ⟨ms,eq,paint⟩ := books s hs
  apply FourSpare.residual_physical lin t sz cap h ms σ sa sb (pin.trans eq)
  intro D num
  exact paint D (by omega)

def seven := Ridge.twelve.filter (fun k => decide (k.2 ≠ (5,5)))
theorem size_seven : seven.length = 7 := by decide +kernel

def Rest (Q : Family) :=
  (∀ a b, degree Q a = 6 → a ≠ b → degree Q b ≤ 3) ∧
  (∀ a b, a ≠ b → degree Q a = 5 → degree Q b = 5 →
      ¬ ∃ U ∈ tri Q, a ∈ U ∧ b ∈ U) ∧
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ seven ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

theorem seven_of_books (books : AllBooks) {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (r : Last.Remainder Q) (no : ¬ Colorable Q) : Rest Q := by
  have limit (i j) (ne : i ≠ j) (di : degree Q i = 5) (dj : degree Q j = 5)
      (join : ∃ U ∈ tri Q, i ∈ U ∧ j ∈ U) := no (colour books lin t sz cap ne di dj join)
  obtain ⟨six,le,U,m,i,j,k,ij,ik,jk,eq,h,best,small⟩ := Ridge.cut12 lin t sz cap r no
  refine ⟨six,limit,le,U,m,i,j,k,ij,ik,jk,eq,List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩,best,small⟩
  intro e
  exact limit j k jk (congrArg Prod.fst e) (congrArg Prod.snd e) ⟨U,m,by simp [eq],by simp [eq]⟩
end EFL13M33Three.FiveBoth
