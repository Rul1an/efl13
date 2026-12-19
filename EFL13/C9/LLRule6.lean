module
public import EFL13.C9.LLAssemble6
public import EFL13.C9.LLDegen
@[expose] public section

/-!
# The rank-six rule, reduced to its combinatorial conditions

`rule6`: a six-point line `L` (h = 7) gives a 13-colouring once the rule has fixed a proper partial
colouring `f` on a set `fixed` of lines containing `L` (colour 0 on `L` and on `M0`, the copies, the
γ class), together with pre-matched points `pm a` for the unused anchors, such that
* (G1)–(G3) and (C1) of `assemble6` already hold for the colours of `fixed` alone (`colsF`);
* (Deg) every nonempty set `S` of the remaining lines of `H'` has a line `M` for which the
  colours `1..12` blocked by fixed neighbours or by `γ` at a pre-matched point, plus the
  neighbours of `M` inside `S`, number fewer than 12.

`greedy_deg` completes `f` with colours `1..12` (never `γ` at a pre-matched point), the colour
sets only grow, and `assemble6` finishes with the cross pairs.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

/-- Colours that the lines of `fixed` through `p` carry. -/
def colsF (F : Finset Line) (L : Line) (fixed : Finset Line) (f : Line → Fin 13) (p : P) :
    Finset (Fin 13) := ((thru (Hp F L) p).filter (· ∈ fixed)).image f

/-- `γ` is forbidden on a line through a pre-matched point. -/
def forb6 (F : Finset Line) (L : Line) (pm : P → P) (γ : Fin 13) (M : Line) : Finset (Fin 13) :=
  if ∃ a ∈ Unused F L, pm a ∈ M then {γ} else ∅

theorem rule6 (g : Space F) (hL : L ∈ F) (seven : (univ \ L).card = 7)
    (fixed : Finset Line) (f : Line → Fin 13) (Lfix : L ∈ fixed) (fL : f L = 0)
    (fprop : ∀ M ∈ fixed, ∀ N ∈ fixed, Conf M N → f M ≠ f N)
    (γ : Fin 13) (γ0 : γ ≠ 0) (pm : P → P)
    (pmX : ∀ a ∈ Unused F L, pm a ∉ L)
    (pminj : ∀ a ∈ Unused F L, ∀ b ∈ Unused F L, pm a = pm b → a = b)
    (G1 : ∀ a ∈ Unused F L, ∀ M ∈ fixed, pm a ∈ M → f M ≠ γ)
    (G2 : ∀ a ∈ Unused F L, (thru (Anc F L) (pm a)).card + o F L (pm a) = 6 →
      (0 : Fin 13) ∈ colsF F L fixed f (pm a))
    (G3 : (Unused F L).Nonempty → ∀ x ∉ L, (thru (Anc F L) x).card + o F L x = 6 →
      (0 : Fin 13) ∈ colsF F L fixed f x ∨ γ ∈ colsF F L fixed f x)
    (C1 : ∀ a ∈ L, 1 ≤ r F L a → ∀ x ∉ L, ({a, x} : Line) ∈ F →
      r F L a + o F L x ≤ 6 + (colsF F L fixed f a ∩ colsF F L fixed f x).card)
    (deg : ∀ S ⊆ Hp F L \ fixed, S.Nonempty → ∃ M ∈ S,
      (univ.erase 0 ∩ (((Hp F L).filter (fun N => N ∈ fixed ∧ Conf M N)).image f ∪
        forb6 F L pm γ M)).card + (S.filter (Conf M)).card < 12) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N := by
  classical
  have pc : (univ.erase (0 : Fin 13)).card = 12 := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  obtain ⟨c, h1, h2, h3⟩ := greedy_deg (Hp F L) fixed f (univ.erase 0) (forb6 F L pm γ)
    (fun S hS hne => by
      obtain ⟨M, hM, hb⟩ := deg S hS hne
      exact ⟨M, hM, by rw [pc]; exact hb⟩)
    (fun M _ N _ hM hN hc => fprop M hM N hN hc)
  have sub : ∀ p, colsF F L fixed f p ⊆ cols F L c p := by
    intro p y hy
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hy
    obtain ⟨hMt, hMf⟩ := mem_filter.1 hM
    exact mem_image.2 ⟨M, hMt, h1 M hMf⟩
  refine assemble6 g hL seven c (by rw [h1 L Lfix, fL])
    (fun M hM N hN ne nd => h3 M hM N hN ⟨ne, nd⟩) γ γ0 pm pmX pminj ?_
    (fun a ha hd => sub _ (G2 a ha hd))
    (fun hU x hx hd => (G3 hU x hx hd).imp (fun h => sub _ h) (fun h => sub _ h))
    (fun a ha r1 x hx hp => (C1 a ha r1 x hx hp).trans
      (Nat.add_le_add_left (card_le_card (inter_subset_inter (sub a) (sub x))) 6))
  intro a ha h
  obtain ⟨M, hM, e⟩ := mem_image.1 h
  obtain ⟨hMH, pmM⟩ := mem_thru.1 hM
  by_cases hMf : M ∈ fixed
  · exact G1 a ha M hMf pmM (by rw [← h1 M hMf]; exact e)
  · have := (h2 M hMH hMf).2
    rw [forb6, ite_eq_left ⟨a, ha, pmM⟩, e] at this
    exact this (mem_singleton_self _)

end LL

