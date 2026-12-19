module
public import EFL13.LLBasic
public import EFL13.Geometry
@[expose] public section

namespace EFL13Geometry
open Finset

/-- Distinct disjoint lines require a different third line for every cross-pair. -/
theorem disjoint_line_count {Q : Family} (g : LL.Space Q) {A B : Line}
    (aQ : A ∈ Q) (bQ : B ∈ Q) (different : A ≠ B) (apart : Disjoint A B) :
    A.card * B.card + 2 ≤ Q.card := by
  let other := (Q.erase A).erase B
  have n := LL.countVia (A ×ˢ B) other (fun xy L => xy.1 ∈ L ∧ xy.2 ∈ L) (by
    intro xy h
    obtain ⟨xa,yb⟩ := mem_product.mp h
    have ne : xy.1 ≠ xy.2 := fun e => disjoint_left.mp apart xa (e ▸ yb)
    obtain ⟨L, member, xl, yl⟩ := g.complete xy.1 xy.2 ne
    have la : L ≠ A := fun e => disjoint_left.mp apart (e ▸ yl) yb
    have lb : L ≠ B := fun e => disjoint_left.mp apart xa (e ▸ xl)
    exact ⟨L,mem_erase.mpr ⟨lb,mem_erase.mpr ⟨la,member⟩⟩,xl,yl⟩) (by
    intro xy h zw k L l hxy hzw
    obtain ⟨xa,yb⟩ := mem_product.mp h
    obtain ⟨za,wb⟩ := mem_product.mp k
    obtain ⟨lb,le⟩ := mem_erase.mp l
    obtain ⟨la,lQ⟩ := mem_erase.mp le
    apply Prod.ext
    · by_contra xz
      exact la (g.eq lQ aQ xz hxy.1 hzw.1 xa za)
    · by_contra yw
      exact lb (g.eq lQ bQ yw hxy.2 hzw.2 yb wb))
  have b' : B ∈ Q.erase A := mem_erase.mpr ⟨different.symm,bQ⟩
  have ca := card_erase_lt_of_mem aQ
  have cb := card_erase_lt_of_mem b'
  change (A ×ˢ B).card ≤ ((Q.erase A).erase B).card at n
  rw [card_product] at n
  omega

theorem fives_meet_below_twenty_seven {Q : Family} (g : LL.Space Q) (few : Q.card ≤ 26)
    {A B : Line} (a : A ∈ Q) (b : B ∈ Q) (fiveA : A.card = 5) (fiveB : B.card = 5) :
    (A ∩ B).Nonempty := by
  by_contra h
  have apart := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have ne : A ≠ B := by
    rintro rfl
    simp_all
  have n := disjoint_line_count g a b ne apart
  rw [fiveA,fiveB] at n
  omega

end EFL13Geometry
