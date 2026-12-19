module
public import EFL13.M33Three.QuadHeavyPairs
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

private theorem numeric_end (n h z : Nat) (many : 14 ≤ n) (size : h ≤ 6) (pack : z ≤ 4)
    (centres : h ≤ 3*z) (inc : 2*n+z ≤ 27+h) (pairs : n+4*h ≤ 18+z+h.choose 2) : False := by
  have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change n+0 ≤ 18+z+0 at pairs
    omega
  · change n+4 ≤ 18+z+0 at pairs
    omega
  · change n+8 ≤ 18+z+1 at pairs
    omega
  · change n+12 ≤ 18+z+3 at pairs
    omega
  · change n+16 ≤ 18+z+6 at pairs
    omega
  · change n+20 ≤ 18+z+10 at pairs
    omega
  · change n+24 ≤ 18+z+15 at pairs
    omega

/-- An eligible centre among all six outside points, including the fourteen-triple boundary. -/
theorem fourteen_centre {Q : Family} (lin : Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1) (many : 14 ≤ count Q 3) :
    ∃ p ∈ (A ∪ B)ᶜ, 5 ≤ degree Q p ∨ (4 ≤ degree Q p ∧
      hits (layer Q (A ∪ B)ᶜ 3) p ≤ hits (layer Q (A ∪ B)ᶜ 1) p) := by
  classical
  let O := (A ∪ B)ᶜ
  let H := O.filter (fun x => 4 ≤ degree Q x)
  let Z := layer Q O 3
  let S := layer Q O 1
  obtain ⟨pos,cap,ident,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  change S.card ≤ 9 at cap
  change (tri Q).card * 2 + Z.card = ∑ x ∈ O, degree Q x + S.card at ident
  have sub : H ⊆ O := filter_subset _ _
  have split := card_sdiff_add_card_eq_card sub
  have cut := sum_sdiff sub (f := degree Q)
  have size := card_le_card sub
  have pack := outer_four lin osize
  change Z.card ≤ 4 at pack
  by_contra! h
  have low : ∑ x ∈ O \ H, degree Q x ≤ (O \ H).card * 3 := by
    apply sum_le_card_nsmul
    intro x hx
    obtain ⟨xo,xh⟩ := mem_sdiff.mp hx
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun hh => xh (mem_filter.mpr ⟨xo,hh⟩)))
  have high : ∑ x ∈ H, degree Q x ≤ H.card * 4 := by
    apply sum_le_card_nsmul
    intro x hx
    exact Nat.le_of_lt_succ (h x (sub hx)).1
  have gap (x) (hx : x ∈ H) : 1 + hits S x ≤ hits Z x := by
    rw [Nat.add_comm]
    exact (h x (sub hx)).2 (mem_filter.mp hx).2
  have weighted := sum_le_sum gap
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at weighted
  have total : ∑ x ∈ H, hits Z x ≤ Z.card * 3 := by
    rw [← layer_sum Q O 3]
    exact sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have pairBound := subset_pressure lin sub pos
  change (tri Q).card + ∑ x ∈ H, hits Z x ≤
    ∑ x ∈ O \ H, degree Q x + Z.card + H.card.choose 2 + ∑ x ∈ H, hits S x at pairBound
  exact numeric_end (tri Q).card H.card Z.card many (by omega) pack (by omega) (by omega) (by omega)

end EFL13M33Three.Outside
