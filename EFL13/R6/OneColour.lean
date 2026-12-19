module
public import EFL13.R6.K0Census
@[expose] public section

namespace EFL13OneColour
open LL Finset

/-- With one nonzero colour both the fixed neighbours and the forbidden
colour contribute to the same singleton in the weight. -/
theorem one_weight (F : Finset Line) (L : Line) (fixed : Finset Line) (f : Line → Fin 13)
    (pm : P → P) (γ : Fin 13) (palette : ∀ M ∈ fixed, f M = 0 ∨ f M = γ) (M : Line) :
    wt6 F L fixed f pm γ M ≤ 1 := by
  unfold wt6
  have sub : (univ.erase 0 ∩ (((Hp F L).filter (fun N => N ∈ fixed ∧ Conf M N)).image f ∪
      forb6 F L pm γ M)) ⊆ ({γ} : Finset (Fin 13)) := by
    intro c h
    obtain ⟨nz,h⟩ := mem_inter.mp h
    have ne := (mem_erase.mp nz).1
    rcases mem_union.mp h with fixedHit | special
    · obtain ⟨N,m,rfl⟩ := mem_image.mp fixedHit
      exact mem_singleton.mpr ((palette N (mem_filter.mp m).2.1).resolve_left ne)
    · unfold forb6 at special
      split_ifs at special with h
      · exact special
      · exact (notMem_empty _ special).elim

  exact (card_le_card sub).trans (by simp)

/-- The heavy-line condition is automatic in the small residual family. -/
theorem small_heavy (F : Finset Line) (L : Line) (fixed : Finset Line) (f : Line → Fin 13)
    (pm : P → P) (γ : Fin 13) (palette : ∀ M ∈ fixed, f M = 0 ∨ f M = γ)
    (small : (ph1 F L fixed).card ≤ 11) :
    ∀ M ∈ heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ),
      wt6 F L fixed f pm γ M +
        ((heavyOf (ph1 F L fixed) (wt6 F L fixed f pm γ)).filter (Conf M)).card < 12 := by
  intro M hm
  let S := ph1 F L fixed
  let w := wt6 F L fixed f pm γ
  have hM : M ∈ S := (mem_filter.mp hm).1
  have sub : (heavyOf S w).filter (Conf M) ⊆ S.erase M := by
    intro N hn
    obtain ⟨mem,ne,_⟩ := mem_filter.mp hn
    exact mem_erase.mpr ⟨ne.symm,(mem_filter.mp mem).1⟩
  have deg := card_le_card sub
  rw [card_erase_of_mem hM] at deg
  have wt := one_weight F L fixed f pm γ palette M
  change S.card ≤ 11 at small
  change w M + ((heavyOf S w).filter (Conf M)).card < 12
  change w M ≤ 1 at wt
  omega

end EFL13OneColour
