module
public import EFL13.M33Three.QuadNineApply
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer doubleCount deg)
set_option maxHeartbeats 2400000
variable {F : Finset Line} {L : Line} {c : Line → Fin 13}

theorem Supply.sum4 (s : Supply F L c) (four : L.card = 4) (f : ℕ → ℕ) :
    (∑ a ∈ L, f (r F L a)) =
    f (s.sizes 0) + f (s.sizes 1) + f (s.sizes 2) + f (s.sizes 3) := by
  have full : L.image s.row = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn s.inj, four, card_univ, Fintype.card_fin])
  calc
    _ = ∑ a ∈ L, f (s.sizes (s.row a)) := sum_congr rfl fun a ha => congrArg f (s.same a ha).symm
    _ = ∑ i ∈ L.image s.row, f (s.sizes i) := by rw [sum_image s.inj]
    _ = _ := by
      rw [full]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc]
      rfl

theorem Quad.noOutside (S : Quad F L) (zero : (outer F L).card = 0)
    (give : demand F L ≤ 8 → ∃ c, Paint F L c ∧ Nonempty (Supply F L c)) :
    Colorable F := by
  rcases S.budget with done | budget
  · exact done
  rw [zero, mul_zero, add_zero] at budget
  obtain ⟨col,paint,⟨s⟩⟩ := give budget
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have many := S.many
  rw [S.tally,zero,add_zero,← rows] at many
  unfold demand at budget
  rw [s.sum4 S.four need] at budget
  have total := s.sum4 S.four (fun n => n)
  rw [total] at many
  obtain ⟨_,patch⟩ := s.patch many budget
  exact patch.complete S.g S.hl S.four paint
end EFL13M33Three.QuadNine
