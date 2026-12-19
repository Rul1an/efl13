module
public import EFL13.C9.LLHeavy
@[expose] public section

/-!
# The rank-six completion reduced to heavy lines

`wt6 M` counts the colours `1..12` that fixed neighbours of `M` carry or that `γ` forbids at `M`.
The phase-1 lines `ph1` are the uncoloured lines of `H'` except the outside 2-lines.
`deg6`: the degeneracy hypothesis of `rule6` holds once every heavy phase-1 line `M` (with
`wt6 M + |phase-1 neighbours| ≥ 12`) has `wt6 M + |heavy neighbours| < 12`. Outside 2-lines
never matter: they have at most ten neighbours in `H'` (`out2_conf`) and at most one forbidden
colour. `rule6h` is `rule6` with this heavy-line condition in place of the degeneracy condition.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

def wt6 (F : Finset Line) (L : Line) (fixed : Finset Line) (f : Line → Fin 13) (pm : P → P)
    (γ : Fin 13) (M : Line) : ℕ :=
  (univ.erase 0 ∩ (((Hp F L).filter (fun N => N ∈ fixed ∧ Conf M N)).image f ∪
    forb6 F L pm γ M)).card

def ph1 (F : Finset Line) (L : Line) (fixed : Finset Line) : Finset Line :=
  (Hp F L \ fixed).filter (fun M => ¬ (M ∈ Out F L ∧ M.card = 2))

theorem forb6_card (pm : P → P) (γ : Fin 13) (M : Line) : (forb6 F L pm γ M).card ≤ 1 := by
  unfold forb6; split_ifs <;> simp

theorem deg6 (g : Space F) (seven : (univ \ L).card = 7) (fixed : Finset Line)
    (f : Line → Fin 13) (pm : P → P) (γ : Fin 13)
    (heavy : ∀ M ∈ heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ),
      wt6 F L fixed f pm γ M +
        ((heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ)).filter (Conf M)).card < 12) :
    ∀ S ⊆ Hp F L \ fixed, S.Nonempty → ∃ M ∈ S, wt6 F L fixed f pm γ M +
      (S.filter (Conf M)).card < 12 := by
  classical
  refine deg_of_heavy _ _ _ (fun M hM hMP => ?_) heavy
  have o2 : M ∈ Out F L ∧ M.card = 2 := by
    by_contra c; exact hMP (mem_filter.2 ⟨hM, c⟩)
  set Fx := (Hp F L).filter (fun N => N ∈ fixed ∧ Conf M N)
  set Tx := (Hp F L \ fixed).filter (Conf M)
  have w : wt6 F L fixed f pm γ M ≤ Fx.card + 1 :=
    (card_le_card inter_subset_right).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (forb6_card pm γ M)))
  have dis : Disjoint Fx Tx := by
    rw [disjoint_left]
    intro N hN hN'
    exact (mem_sdiff.1 (mem_filter.1 hN').1).2 (mem_filter.1 hN).2.1
  have sub : Fx ∪ Tx ⊆ (Hp F L).filter (Conf M) := by
    intro N hN
    rcases mem_union.1 hN with h | h
    · exact mem_filter.2 ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.2⟩
    · exact mem_filter.2 ⟨(mem_sdiff.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
  have := (card_le_card sub).trans (out2_conf g seven o2.1 o2.2)
  rw [card_union_of_disjoint dis] at this
  omega

theorem rule6h (g : Space F) (hL : L ∈ F) (seven : (univ \ L).card = 7)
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
    (heavy : ∀ M ∈ heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ),
      wt6 F L fixed f pm γ M +
        ((heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ)).filter (Conf M)).card < 12) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N :=
  rule6 g hL seven fixed f Lfix fL fprop γ γ0 pm pmX pminj G1 G2 G3 C1
    (deg6 g seven fixed f pm γ heavy)

end LL

