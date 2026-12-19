module
public import EFL13.Geometry
public import EFL13.M20.Telling
@[expose] public section

namespace EFL13Geometry
open Finset

def evens (Q : Family) := Q.filter (fun L => L.card = 2 ∨ L.card = 4)

private theorem local_even {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (x : Fin 13) :
    ((evens Q).filter (x ∈ ·)).card % 2 = 0 := by
  let S := Q.filter (x ∈ ·)
  have terms (L) (hL : L ∈ S) :
      (L.card - 1) % 2 = (if L.card = 2 ∨ L.card = 4 then 1 else 0) % 2 := by
    have mem := (mem_filter.mp hL).1
    have lo := g.size L mem
    have hi := cap L mem
    interval_cases L.card <;> decide
  have b := EFLLeeg15.graadL g x
  change (∑ L ∈ S, (L.card - 1)) = 12 at b
  have e : (∑ L ∈ S, (L.card - 1)) % 2 =
      (∑ L ∈ S, (if L.card = 2 ∨ L.card = 4 then 1 else 0 : Nat)) % 2 := by
    rw [sum_nat_mod, sum_congr rfl terms, ← sum_nat_mod]
  rw [b, sum_boole] at e
  simpa [evens,S,filter_filter,and_comm] using e.symm

theorem second_even_line {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) {A : Line} (ha : A ∈ Q) (hc : A.card = 2 ∨ A.card = 4)
    (x : Fin 13) (hx : x ∈ A) : ∃ L ∈ (evens Q).erase A, x ∈ L := by
    have ae : A ∈ evens Q := mem_filter.mpr ⟨ha,hc⟩
    let T := (evens Q).filter (x ∈ ·)
    have mem : A ∈ T := mem_filter.mpr ⟨ae,hx⟩
    have par := local_even g cap x
    change T.card % 2 = 0 at par
    have pos := (card_pos.mpr ⟨A,mem⟩ : 0 < T.card)
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (T.erase A).card by rw [card_erase_of_mem mem]; omega)
    obtain ⟨ne,h⟩ := mem_erase.mp hL
    obtain ⟨he,through⟩ := mem_filter.mp h
    exact ⟨L,mem_erase.mpr ⟨ne,he⟩,through⟩

/-- On thirteen points, even-sized lines cover each of their points an even
number of times. Every point on an even line needs a distinct second even line. -/
theorem even_line_needs_others {Q : Family} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) {A : Line} (ha : A ∈ Q) (hc : A.card = 2 ∨ A.card = 4) :
    A.card + 1 ≤ (evens Q).card := by
  classical
  have ae : A ∈ evens Q := mem_filter.mpr ⟨ha,hc⟩
  have inc : A ⊆ ((evens Q).erase A).biUnion (fun L => L ∩ A) := by
    intro x hx
    obtain ⟨L,hl,hxL⟩ := second_even_line g cap ha hc x hx
    exact mem_biUnion.mpr ⟨L,hl,mem_inter.mpr ⟨hxL,hx⟩⟩
  have b := (card_le_card inc).trans (card_biUnion_le)
  have leOne (L) (hl : L ∈ (evens Q).erase A) : (L ∩ A).card ≤ 1 :=
    g.linear L (mem_filter.mp (mem_erase.mp hl).2).1 A ha (mem_erase.mp hl).1
  have e := b.trans (sum_le_sum leOne)
  rw [sum_const,card_erase_of_mem ae,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  have pos := (card_pos.mpr ⟨A,ae⟩ : 0 < (evens Q).card)
  omega

private theorem evens_count (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) :
    (evens Q).card + count Q 3 + count Q 5 = Q.card := by
  rw [card_eq_sum_ones (s := Q)]
  have split (L) (hL : L ∈ Q) : (1 : Nat) = (if L.card = 2 ∨ L.card = 4 then 1 else 0) +
      (if L.card = 3 then 1 else 0) + (if L.card = 5 then 1 else 0) := by
    have lo := size L hL
    have hi := cap L hL
    interval_cases L.card <;> decide
  rw [sum_congr rfl split,sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,sum_boole]
  rfl

theorem even_capacity {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5) :
    (0 < count Q 4 → count Q 3 + count Q 5 + 5 ≤ Q.card) ∧
    (count Q 3 + count Q 5 < Q.card → count Q 3 + count Q 5 + 3 ≤ Q.card) := by
  have ct := evens_count Q size cap
  constructor
  · intro h
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (Q.filter (·.card = 4)).card from h)
    obtain ⟨mem,s⟩ := mem_filter.mp ha
    have := even_line_needs_others ⟨size,linear,cover⟩ cap mem (Or.inr s)
    omega
  · intro h
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (evens Q).card by omega)
    obtain ⟨mem,s⟩ := mem_filter.mp ha
    have := even_line_needs_others ⟨size,linear,cover⟩ cap mem s
    have := size A mem
    omega

end EFL13Geometry
