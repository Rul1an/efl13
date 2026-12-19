module
public import EFL13.BoundedFreshHall
@[expose] public section

/-!
# Een zo vers mogelijke kleurkeuze

`exists_vers`: als er een injectieve keuze uit de lijsten bestaat en elke nog ongebruikte kleur in elke lijst zit,
dan bestaat er een injectieve keuze die óf alleen ongebruikte kleuren neemt, óf alle ongebruikte kleuren opmaakt.
Dit is de stap "een oude kleur mag altijd door een nog geheel ongebruikte worden vervangen" uit
`bounded-rank-schedule/BEWIJS.md`.
-/

namespace UniverseelLean

open Finset

theorem exists_vers {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (allowed : I → Finset C) (used : C → ℕ)
    (vrij : ∀ i c, used c = 0 → c ∈ allowed i)
    (h : ∃ f : I → C, Function.Injective f ∧ ∀ i, f i ∈ allowed i) :
    ∃ f : I → C, Function.Injective f ∧ (∀ i, f i ∈ allowed i) ∧
      ((∀ i, used (f i) = 0) ∨ ∀ c, used c = 0 → ∃ i, f i = c) := by
  classical
  have hne : (univ.filter fun f : I → C => Function.Injective f ∧ ∀ i, f i ∈ allowed i).Nonempty := by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, mem_filter.2 ⟨mem_univ _, hf⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image _
    (fun f : I → C => (univ.filter fun i => used (f i) ≠ 0).card) hne
  obtain ⟨-, hinj, hall⟩ := mem_filter.1 hf
  refine ⟨f, hinj, hall, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨i₀, hi₀⟩ := not_forall.1 h1
  obtain ⟨c₀, hc₀⟩ := not_forall.1 h2
  obtain ⟨hc₀u, hc₀r⟩ := Classical.not_imp.1 hc₀
  have hinj' : Function.Injective (Function.update f i₀ c₀) := by
    intro i j hij
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · rw [hi, hj]
    · exfalso
      rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact hc₀r ⟨j, hij.symm⟩
    · exfalso
      rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact hc₀r ⟨i, hij⟩
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hinj hij
  have hall' : ∀ i, Function.update f i₀ c₀ i ∈ allowed i := by
    intro i
    by_cases hi : i = i₀
    · rw [hi, Function.update_self]
      exact vrij i₀ c₀ hc₀u
    · rw [Function.update_of_ne hi]
      exact hall i
  have hlt : (univ.filter fun i => used (Function.update f i₀ c₀ i) ≠ 0).card
      < (univ.filter fun i => used (f i) ≠ 0).card := by
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩, ?_⟩
      intro hmem
      have h0 := (mem_filter.1 hmem).2
      rw [Function.update_self] at h0
      exact h0 hc₀u
    · intro i hi
      have h0 := (mem_filter.1 hi).2
      by_cases hii : i = i₀
      · rw [hii, Function.update_self] at h0
        exact absurd hc₀u h0
      · rw [Function.update_of_ne hii] at h0
        exact mem_filter.2 ⟨mem_univ _, h0⟩
  exact absurd (hmin _ (mem_filter.2 ⟨mem_univ _, hinj', hall'⟩)) (not_le.2 hlt)

end UniverseelLean

