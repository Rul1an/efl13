module
public import Mathlib.Data.Finset.Card
@[expose] public section

/-!
# Onderdeel 1A: kernlemma (Bondy–Boppana–Siegel)

If every subset of `W` has a kernel for the arc relation `r`, and every vertex of
`V ⊆ W` has more colours than out-neighbours inside `V`, then `V` has a proper
`L`-colouring (adjacent vertices along an arc get different colours).
-/

open Finset

namespace BKW

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `K` is a kernel of `S`: independent, and every vertex of `S \ K` has an arc into `K`. -/
def IsKernel (r : ι → ι → Prop) (S K : Finset ι) : Prop :=
  K ⊆ S ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ r x y) ∧ ∀ x ∈ S, x ∉ K → ∃ y ∈ K, r x y

theorem kernel_colouring [Nonempty κ] (r : ι → ι → Prop) [DecidableRel r] (W : Finset ι)
    (hker : ∀ S ⊆ W, ∃ K, IsKernel r S K) (V : Finset ι) (hVW : V ⊆ W) (L : ι → Finset κ)
    (hL : ∀ v ∈ V, #(V.filter (r v)) < #(L v)) :
    ∃ c : ι → κ, (∀ v ∈ V, c v ∈ L v) ∧ ∀ u ∈ V, ∀ v ∈ V, r u v → c u ≠ c v := by
  classical
  induction V using Finset.strongInduction generalizing L with
  | H V ih =>
  rcases V.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨fun _ => Classical.arbitrary κ, by simp, by simp⟩
  obtain ⟨γ, hγ⟩ : (L v).Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hL v hv))
  set S := V.filter (fun u => γ ∈ L u) with hS
  obtain ⟨K, hKS, hKind, hKabs⟩ := hker S ((filter_subset _ _).trans hVW)
  have hvS : v ∈ S := mem_filter.2 ⟨hv, hγ⟩
  have hKne : K.Nonempty := by
    by_cases hvK : v ∈ K
    · exact ⟨v, hvK⟩
    · obtain ⟨y, hy, -⟩ := hKabs v hvS hvK
      exact ⟨y, hy⟩
  have hKV : K ⊆ V := hKS.trans (filter_subset _ _)
  let L' : ι → Finset κ := fun u => if u ∈ S then (L u).erase γ else L u
  have hL' : ∀ u ∈ V \ K, #((V \ K).filter (r u)) < #(L' u) := by
    intro u hu
    obtain ⟨huV, huK⟩ := mem_sdiff.1 hu
    have hsub : (V \ K).filter (r u) ⊆ V.filter (r u) :=
      filter_subset_filter _ sdiff_subset
    by_cases huS : u ∈ S
    · obtain ⟨y, hyK, hy⟩ := hKabs u huS huK
      have hγu : γ ∈ L u := (mem_filter.1 huS).2
      have h1 : (V \ K).filter (r u) ⊆ (V.filter (r u)).erase y := by
        intro z hz
        refine mem_erase.2 ⟨?_, hsub hz⟩
        rintro rfl
        exact (mem_sdiff.1 (mem_filter.1 hz).1).2 hyK
      have h2 : y ∈ V.filter (r u) := mem_filter.2 ⟨hKV hyK, hy⟩
      have h3 := card_le_card h1
      rw [card_erase_of_mem h2] at h3
      have h4 : #(L' u) = #(L u) - 1 := by
        simp only [L', ite_eq_left huS, card_erase_of_mem hγu]
      have h5 := hL u huV
      have h6 := card_pos.2 ⟨y, h2⟩
      omega
    · have h4 : L' u = L u := by simp only [L', ite_eq_right huS]
      rw [h4]
      exact lt_of_le_of_lt (card_le_card hsub) (hL u huV)
  obtain ⟨c', hc'L, hc'p⟩ :=
    ih (V \ K) (sdiff_ssubset hKV hKne) (sdiff_subset.trans hVW) L' hL'
  have hsubL : ∀ w ∈ V \ K, c' w ∈ L w := by
    intro w hw
    have := hc'L w hw
    by_cases hwS : w ∈ S
    · simp only [L', ite_eq_left hwS] at this
      exact mem_of_mem_erase this
    · simpa only [L', ite_eq_right hwS] using this
  have hneγ : ∀ w ∈ V \ K, c' w ≠ γ := by
    intro w hw heq
    have := hc'L w hw
    by_cases hwS : w ∈ S
    · simp only [L', ite_eq_left hwS] at this
      exact (mem_erase.1 this).1 heq
    · exact hwS (mem_filter.2 ⟨(mem_sdiff.1 hw).1, heq ▸ hsubL w hw⟩)
  refine ⟨fun u => if u ∈ K then γ else c' u, ?_, ?_⟩
  · intro u hu
    by_cases huK : u ∈ K
    · simp only [ite_eq_left huK]
      exact (mem_filter.1 (hKS huK)).2
    · simp only [ite_eq_right huK]
      exact hsubL u (mem_sdiff.2 ⟨hu, huK⟩)
  · intro u hu w hw huw
    by_cases huK : u ∈ K <;> by_cases hwK : w ∈ K
    · exact absurd huw (hKind u huK w hwK)
    · simp only [ite_eq_left huK, ite_eq_right hwK]
      exact (hneγ w (mem_sdiff.2 ⟨hw, hwK⟩)).symm
    · simp only [ite_eq_right huK, ite_eq_left hwK]
      exact hneγ u (mem_sdiff.2 ⟨hu, huK⟩)
    · simp only [ite_eq_right huK, ite_eq_right hwK]
      exact hc'p u (mem_sdiff.2 ⟨hu, huK⟩) w (mem_sdiff.2 ⟨hw, hwK⟩) huw

end BKW

