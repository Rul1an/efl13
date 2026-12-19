module
public import EFL13.M33Three.SingleRegular
public import EFL13.M33Three.SingleExtend
public import EFL13.M33Three.WideSplit
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {x h k : Fin 13} {T : Line}

theorem excess (t : count Q 3 = 13) (dx : degree Q x = 1)
    (rest : ∀ p, p ≠ x → 3 ≤ degree Q p) : ∑ p : Fin 13, (degree Q p - 3) ≤ 2 := by
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have point (p : Fin 13) (_ : p ∈ univ) :
      3 + (degree Q p - 3) = degree Q p + (if p = x then 2 else 0) := by
    by_cases px : p = x
    · simp [px,dx]
    have := rest p px
    rw [ite_eq_right px]
    omega
  have eq := sum_congr rfl point
  rw [sum_add_distrib,sum_add_distrib,total,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,sum_ite_eq',ite_eq_left (mem_univ x)] at eq
  omega

theorem obstruction (lin : Linear Q) (t : count Q 3 = 13) (dx : degree Q x = 1)
    (rest : ∀ p, p ≠ x → 3 ≤ degree Q p) {U : Family} (us : U ⊆ tri Q)
    (seven : U.card = 7) (clique : AllMeet U) : False := by
  obtain ⟨F,card,plane⟩ := clique_support lin us seven clique
  obtain ⟨_,_,_,outer,inner⟩ := Wide.fano_split lin t (excess t dx rest) card plane
  have bound (B) := deg_mono (show withinSet Q B ⊆ tri Q from filter_subset _ _) x
  by_cases inside : x ∈ F
  · have := inner x inside
    have := bound F
    omega
  have := outer x (mem_compl.mpr inside)
  have := bound Fᶜ
  omega

theorem triples (lin : Linear Q) (t : count Q 3 = 13) (dx : degree Q x = 1)
    (rest : ∀ p, p ≠ x → 3 ≤ degree Q p) (top : ∀ p, degree Q p ≤ 4) :
    Six (tri Q) := by
  by_contra no
  obtain ⟨S,sub,crit⟩ := critical_exists no
  have small : S.card ≤ 13 := (card_le_card sub).trans (show (tri Q).card ≤ 13 from t.le)
  have cap (p) := (deg_mono sub p).trans (top p)
  have hh : (high S).card ≤ 2 := by
    have le := sum_le_sum (s:=univ) (fun p _ =>
      show (if 4 ≤ degree S p then 1 else 0) ≤ degree Q p - 3 from by
        have := deg_mono sub p
        split <;> omega)
    rw [← card_filter] at le
    exact le.trans (excess t dx rest)
  by_cases tiny : S.card ≤ 8
  · obtain ⟨U,us,n,cl⟩ := small_clique sub crit tiny
    exact obstruction lin t dx rest (us.trans sub) n cl
  rcases (spectrum lin sub crit small cap hh).2 with reg|leaf
  · have le (p) : degree S p ≤ 3 := by
      by_contra! big
      have m : p ∈ high S := mem_filter.mpr ⟨mem_univ _,big⟩
      rw [card_eq_zero.mp reg] at m
      exact notMem_empty _ m
    have n : S.card ≤ 12 := by
      have lt := sum_lt_sum (s:=univ) (f:=degree S) (g:=fun _ => 3)
        (fun p _ => le p) ⟨x,mem_univ _,by have := deg_mono sub x; omega⟩
      rw [volume sub,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lt
      omega
    have up := sum_le_sum (s:=univ) fun p _ => Nat.mul_le_mul_right (degree S p) (le p)
    rw [← mul_sum,volume sub] at up
    have := SixCore.strict lin sub crit (by omega) n
    omega
  obtain ⟨U,us,n,cl⟩ := leaf_clique lin sub crit small cap hh leaf
  exact obstruction lin t dx rest (us.trans sub) n cl

theorem colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (dx : degree Q x = 1) (rest : ∀ p, p ≠ x → 3 ≤ degree Q p)
    (top : ∀ p, degree Q p ≤ 4) : Colorable Q :=
  extend lin sz cov cap t dx rest (triples lin t dx rest top)
end EFL13M33Three.Outside.Regular.Single
