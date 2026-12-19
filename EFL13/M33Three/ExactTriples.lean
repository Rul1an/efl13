module
public import EFL13.M33Three.ResidualTriples
public import EFL13.M33Three.PairDerivationSound
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

def room (S : Family) : ℕ := count S 3 + (∑ p, (unused S p).card / 2) / 3

theorem count_le_room {S Q : Family} (lin : Linear Q) (sub : S ⊆ Q) :
    count Q 3 ≤ room S := by
  have incl : tri S ⊆ tri Q := filter_subset_filter _ sub
  have diff : tri (Q \ S) = tri Q \ tri S := by
    ext L
    simp [tri]
    tauto
  have total := card_sdiff_add_card_eq_card incl
  rw [← diff] at total
  have cap := residual_bound lin sub
  change 3 * (tri (Q \ S)).card ≤ _ at cap
  change (tri Q).card ≤ (tri S).card + _ / 3
  omega

def ExactSol (t : ℕ) (S : Family) := ∀ Q : Family, Linear Q → (∀ L ∈ Q, 2 ≤ L.card) →
    S ⊆ Q → (∀ L ∈ Q, 4 ≤ L.card → L ∈ S) → count Q 3 = t → Colorable Q

theorem impossible_exact {t S} (small : room S < t) : ExactSol t S := by
  intro Q lin _ sub _ n
  exact False.elim (by have := count_le_room lin sub; omega)

theorem exact_of_covers {t S}
    (h : ∀ Q : Family, Linear Q → Covers Q → (∀ L ∈ Q, 2 ≤ L.card) →
       S ⊆ Q → (∀ L ∈ Q, 4 ≤ L.card → L ∈ S) → count Q 3 = t → Colorable Q) :
    ExactSol t S := by
  intro Q lin sz sub long eq
  apply of_completion
  apply h _ (linear_completion lin) (covers_completion Q) (length_completion sz) (sub.trans (subset_completion Q))
  · intro L hl big
    rcases mem_union.mp hl with old | new
    · exact long L old big
    · have := (mem_missing.mp new).1
      omega
  · change (tri (completion Q)).card = t
    rw [tri_completion]
    exact eq

theorem exact_branch {S : Family} {t : ℕ} {x y : Fin 13} (ne : x ≠ y)
    (each : ∀ L ∈ pairChoices S x y, t ≤ room (insert L S) → ExactSol t (insert L S)) :
    ExactSol t S := by
  apply exact_of_covers
  intro Q lin cov sz sub long eq
  obtain ⟨L,hL,hx,hy⟩ := cov x y ne
  have opts : L ∈ pairChoices S x y := by
    refine mem_filter.mpr ⟨mem_univ _,hx,hy,?_,?_⟩
    · by_cases s : L.card ≤ 3
      · exact Or.inr s
      · exact Or.inl (long L hL (by omega))
    · intro A hA
      by_cases e : L = A
      · exact Or.inl e
      · exact Or.inr (lin L hL A (sub hA) e)
  have incl := insert_subset hL sub
  exact each L opts (eq ▸ count_le_room lin incl) Q lin sz incl
    (fun A hA big => mem_insert_of_mem (long A hA big)) eq

end EFL13M33Three.Outside
