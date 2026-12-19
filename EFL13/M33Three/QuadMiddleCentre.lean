module
public import EFL13.M33Three.QuadFourteenCentre
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Each outer point belongs to at most two entirely exterior triples. -/
theorem local_outer {Q : Family} (lin : Linear Q) {O : Line} (six : O.card = 6)
    (x : Fin 13) (hx : x ∈ O) : hits (layer Q O 3) x ≤ 2 := by
  let F := layer Q O 3
  have eq : ClaudeM36.triples F = F := by
    ext T
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,(mem_filter.mp (mem_filter.mp h).1).2⟩⟩
  have linear : Linear F := fun T ht S hs => lin T (mem_filter.mp (mem_filter.mp ht).1).1
      S (mem_filter.mp (mem_filter.mp hs).1).1
  have bound := ClaudeM36.deg_le F linear x (O.erase x) (by
    intro T ht _ y hy
    rw [eq] at ht
    have top : O ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by
      have := (mem_filter.mp ht).2
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      omega)
    exact mem_erase.mpr ⟨ne_of_mem_erase hy, (top ▸ inter_subset_left : T ⊆ O) (mem_of_mem_erase hy)⟩)
  rw [card_erase_of_mem hx,six,ClaudeM36.tdeg,eq] at bound
  change 2 * hits (layer Q O 3) x ≤ 6-1 at bound
  omega

/-- At sixteen triples a degree-four choice can require two AB lines.
At fifteen triples it can require one AB line as well as AB ≥ OO. -/
theorem middle_centre (tight : Bool) {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    (many : (if tight then 16 else 15) ≤ count Q 3) :
    ∃ p ∈ (A ∪ B)ᶜ, 5 ≤ degree Q p ∨ (4 ≤ degree Q p ∧
        (if tight then 2 else 1) ≤ hits (layer Q (A ∪ B)ᶜ 1) p ∧
        hits (layer Q (A ∪ B)ᶜ 3) p ≤ hits (layer Q (A ∪ B)ᶜ 1) p) := by
  classical
  let O := (A ∪ B)ᶜ
  let H := O.filter (fun x => 4 ≤ degree Q x)
  let Z := layer Q O 3
  let S := layer Q O 1
  obtain ⟨positive,cap,ident,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  change S.card ≤ 9 at cap
  change (tri Q).card * 2 + Z.card = ∑ x ∈ O, degree Q x + S.card at ident
  change (if tight then 16 else 15) ≤ (tri Q).card at many
  have sub : H ⊆ O := filter_subset _ _
  have split := card_sdiff_add_card_eq_card sub
  have cut := sum_sdiff sub (f := degree Q)
  have cutA := sum_sdiff sub (f := hits S)
  change ∑ x ∈ O \ H, hits S x + ∑ x ∈ H, hits S x = ∑ x ∈ O, hits (layer Q O 1) x at cutA
  rw [layer_sum,Nat.mul_one] at cutA
  change _ = S.card at cutA
  by_contra! h
  have low (x) (hx : x ∈ O \ H) : degree Q x ≤ 3 := by
    obtain ⟨ho,hh⟩ := mem_sdiff.mp hx
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun hd => hh (mem_filter.mpr ⟨ho,hd⟩)))
  have lowD := sum_le_card_nsmul (O \ H) (degree Q) 3 low
  have lowA := sum_le_card_nsmul (O \ H) (hits S) 3 (fun x hx =>
    (card_le_card (show (S.filter (x ∈ ·)) ⊆ (tri Q).filter (x ∈ ·) from
      fun L hl => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2⟩)).trans
      (low x hx))
  have hiD := sum_le_card_nsmul H (degree Q) 4 (fun x hx => Nat.le_of_lt_succ (h x (sub hx)).1)
  simp only [smul_eq_mul] at lowD lowA hiD
  change (∑ x ∈ O \ H, degree Q x) ≤ (O \ H).card * 3 at lowD
  change (∑ x ∈ O \ H, hits S x) ≤ (O \ H).card * 3 at lowA
  change (∑ x ∈ H, degree Q x) ≤ H.card * 4 at hiD
  have cap2 (x) (hx : x ∈ H) : hits Z x ≤ 2 := local_outer lin osize x (sub hx)
  have bad (x) (hx : x ∈ H) : (if tight then 2 else 1) ≤ hits S x → hits S x < hits Z x :=
    (h x (sub hx)).2 (mem_filter.mp hx).2
  cases tight with
  | true =>
    change 16 ≤ (tri Q).card at many
    have hA := sum_le_card_nsmul H (hits S) 1 (fun x hx => by
      have neg : 2 ≤ hits S x → hits S x < hits Z x := bad x hx
      have := cap2 x hx
      omega)
    simp only [smul_eq_mul,Nat.mul_one] at hA
    change (∑ x ∈ H, hits S x) ≤ H.card at hA
    omega
  | false =>
    change 15 ≤ (tri Q).card at many
    have gap (x) (hx : x ∈ H) : 2 * hits S x ≤ hits Z x := by
      have neg : 1 ≤ hits S x → hits S x < hits Z x := bad x hx
      have := cap2 x hx
      omega
    have bound := sum_le_sum gap
    rw [← mul_sum] at bound
    have total : ∑ x ∈ H, hits Z x ≤ Z.card * 3 := by
      rw [← layer_sum Q O 3]
      exact sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    have hcard : H.card = 3 := by omega
    have pairBound := subset_pressure lin sub positive
    change (tri Q).card + ∑ x ∈ H, hits Z x ≤
      ∑ x ∈ O \ H, degree Q x + Z.card + H.card.choose 2 + ∑ x ∈ H, hits S x at pairBound
    rw [hcard] at pairBound
    have choose : Nat.choose 3 2 = 3 := by decide
    rw [choose] at pairBound
    omega

end EFL13M33Three.Outside
