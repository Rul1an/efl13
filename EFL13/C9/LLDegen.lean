module
public import EFL13.LLGreedy
@[expose] public section

/-!
# Greedy completion along a degeneracy order

`greedy_deg`: the lines of `T` outside `fixed` can be coloured from `pal`, avoiding a forbidden set
`forb M` per line and keeping the colours of `fixed`, when every nonempty set `S` of uncoloured
lines has a line `M` whose palette colours blocked by fixed neighbours or `forb M`, plus its
neighbours inside `S`, number fewer than `|pal|`. Colour `S` without `M` first, then `M` last.
For the rank-six rule this is the completion step with `pal = {1, …, 12}` and `forb` the colour `γ`
at the pre-matched points.
-/

open Finset

namespace LL

theorem greedy_deg (T fixed : Finset Line) (f : Line → Fin 13) (pal : Finset (Fin 13))
    (forb : Line → Finset (Fin 13))
    (deg : ∀ S ⊆ T \ fixed, S.Nonempty → ∃ M ∈ S,
      (pal ∩ ((T.filter (fun N => N ∈ fixed ∧ Conf M N)).image f ∪ forb M)).card +
        (S.filter (Conf M)).card < pal.card)
    (fprop : ∀ M ∈ T, ∀ N ∈ T, M ∈ fixed → N ∈ fixed → Conf M N → f M ≠ f N) :
    ∃ c : Line → Fin 13, (∀ M ∈ fixed, c M = f M) ∧
      (∀ M ∈ T, M ∉ fixed → c M ∈ pal ∧ c M ∉ forb M) ∧
      ∀ M ∈ T, ∀ N ∈ T, Conf M N → c M ≠ c N := by
  classical
  suffices H : ∀ n, ∀ S, S ⊆ T \ fixed → S.card = n → ∃ c : Line → Fin 13,
      (∀ M ∈ fixed, c M = f M) ∧ (∀ M ∈ S, c M ∈ pal ∧ c M ∉ forb M) ∧
      ∀ M ∈ T, ∀ N ∈ T, (M ∈ fixed ∨ M ∈ S) → (N ∈ fixed ∨ N ∈ S) → Conf M N → c M ≠ c N by
    obtain ⟨c, h1, h2, h3⟩ := H _ (T \ fixed) subset_rfl rfl
    refine ⟨c, h1, fun M hM hf => h2 M (mem_sdiff.2 ⟨hM, hf⟩), fun M hM N hN hc => ?_⟩
    have cover : ∀ K ∈ T, K ∈ fixed ∨ K ∈ T \ fixed := fun K hK => by
      by_cases h : K ∈ fixed
      · exact Or.inl h
      · exact Or.inr (mem_sdiff.2 ⟨hK, h⟩)
    exact h3 M hM N hN (cover M hM) (cover N hN) hc
  intro n
  induction n with
  | zero =>
    intro S _ hS
    rw [card_eq_zero] at hS
    subst hS
    refine ⟨f, fun _ _ => rfl, by simp, ?_⟩
    rintro M hM N hN (hm | hm) (hn | hn) hc
    · exact fprop M hM N hN hm hn hc
    all_goals simp at *
  | succ n ih =>
    intro S hS hcard
    obtain ⟨M, hMS, hb⟩ := deg S hS (card_pos.1 (by omega))
    obtain ⟨c, h1, h2, h3⟩ := ih (S.erase M) ((erase_subset _ _).trans hS)
      (by rw [card_erase_of_mem hMS]; omega)
    have hMf : M ∉ fixed := (mem_sdiff.1 (hS hMS)).2
    set A := (T.filter (fun N => N ∈ fixed ∧ Conf M N)).image f ∪ forb M with hA
    set B := ((S.erase M).filter (Conf M)).image c with hB
    have eqS : (S.erase M).filter (Conf M) = S.filter (Conf M) := by
      ext N
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨-, h⟩, hc⟩; exact ⟨h, hc⟩
      · rintro ⟨h, hc⟩; exact ⟨⟨fun e => hc.1 e.symm, h⟩, hc⟩
    obtain ⟨d, hd⟩ : ((pal \ A) \ B).Nonempty := by
      rw [← card_pos]
      have e1 := card_sdiff_add_card_inter pal A
      have e2 := le_card_sdiff B (pal \ A)
      have e3 : B.card ≤ (S.filter (Conf M)).card := eqS ▸ card_image_le
      omega
    obtain ⟨hd1, hdB⟩ := mem_sdiff.1 hd
    obtain ⟨dpal, hdA⟩ := mem_sdiff.1 hd1
    have side : ∀ K ∈ T, (K ∈ fixed ∨ K ∈ S) → K ≠ M → Conf M K → c K ≠ d := by
      intro K hK hk ne hc e
      rcases hk with hk | hk
      · rw [h1 K hk] at e
        exact hdA (mem_union_left _ (mem_image.2 ⟨K, mem_filter.2 ⟨hK, hk, hc⟩, e⟩))
      · exact hdB (mem_image.2 ⟨K, mem_filter.2 ⟨mem_erase.2 ⟨ne, hk⟩, hc⟩, e⟩)
    have val : ∀ K, K ≠ M → (K ∈ fixed ∨ K ∈ S) → (K ∈ fixed ∨ K ∈ S.erase M) := by
      rintro K ne (h | h)
      · exact Or.inl h
      · exact Or.inr (mem_erase.2 ⟨ne, h⟩)
    refine ⟨Function.update c M d, fun N hN => ?_, fun N hN => ?_, ?_⟩
    · have ne : N ≠ M := fun e => hMf (e ▸ hN)
      rw [Function.update_of_ne ne]
      exact h1 N hN
    · by_cases e : N = M
      · subst e
        rw [Function.update_self]
        exact ⟨dpal, fun h => hdA (mem_union_right _ h)⟩
      · rw [Function.update_of_ne e]
        exact h2 N (mem_erase.2 ⟨e, hN⟩)
    · intro P hP N hN hp hn hc
      by_cases eP : P = M <;> by_cases eN : N = M
      · exact absurd (eP.trans eN.symm) hc.1
      · rw [eP] at hc ⊢
        rw [Function.update_self, Function.update_of_ne eN]
        exact (side N hN hn eN hc).symm
      · rw [eN] at hc ⊢
        rw [Function.update_self, Function.update_of_ne eP]
        exact side P hP hp eP ⟨hc.1.symm, fun h => hc.2 h.symm⟩
      · rw [Function.update_of_ne eP, Function.update_of_ne eN]
        exact h3 P hP N hN (val P eP hp) (val N eN hn) hc

end LL

