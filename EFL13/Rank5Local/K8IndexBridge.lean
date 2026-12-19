module
public import EFL13.Rank5Local.K8Assembled
public import EFL13.Rank5Local.K8LineCount
@[expose] public section

namespace EFLK8Index
open Finset EFLK8LineCount EFLMask EFLRainbow8 EFLOuter8 EFL13Completion
attribute [local instance 2500] Finset.decidableDforallFinset

def word (i : Fin 28) : Nat := mask (ends i)
theorem listing : (List.finRange 28).map word = edges := by decide +kernel
theorem points : ∀ i, vertices (word i) = ends i := by decide +kernel
theorem overlaps : ∀ i j, incident (word i) (word j) = true ↔ ((ends i) ∩ (ends j)).Nonempty := by decide +kernel
theorem distinguishes : Function.Injective word := by decide +kernel

/-- A coloring proved on the finite edge-index type applies to the actual encoded family. -/
theorem assembled (k : Nat → Fin 6) (f : Fin 28 → Fin 13) (h : Fin 5 × Fin 8 → Fin 13)
    (proper : ∀ i j, i ≠ j → ((ends i) ∩ (ends j)).Nonempty → f i ≠ f j)
    (rain : ∀ a i j, i ≠ j → k (word i) = digit a → k (word j) = digit a → f i ≠ f j)
    (carried : ∀ i, k (word i) ≠ 0 → f i ≠ 0)
    (crossNZ : ∀ e ∈ crossings k, h e ≠ 0)
    (point : ∀ e ∈ crossings k, ∀ i, e.2 ∈ ends i → h e ≠ f i)
    (anchor : ∀ e ∈ crossings k, ∀ i, k (word i) = digit e.1 → h e ≠ f i)
    (bip : ∀ e ∈ crossings k, ∀ d ∈ crossings k, e ≠ d → (e.1 = d.1 ∨ e.2 = d.2) → h e ≠ h d) :
    Colorable (keyFamily edges k) := by
  classical
  have rep (m) (hm : m ∈ edges) : ∃ i, word i = m := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (listing.symm ▸ hm)
    exact ⟨i,eq⟩
  let col (m : Nat) := if hit : ∃ i, word i = m then f hit.choose else 0
  have on (i) : col (word i) = f i := by
    have hit : ∃ j, word j = word i := ⟨i,rfl⟩
    simp only [col,dite_eq_left hit,distinguishes hit.choose_spec]
  apply EFLK8Assembled.assembled k col h
  · intro a ha b hb ne hit
    obtain ⟨i,rfl⟩ := rep _ ha
    obtain ⟨j,rfl⟩ := rep _ hb
    simpa only [on] using proper i j (fun eq => ne (congrArg _ eq)) ((overlaps i j).mp hit)
  · intro a m hm n hn ne
    obtain ⟨mi,ma⟩ := mem_filter.mp hm
    obtain ⟨ni,na⟩ := mem_filter.mp hn
    obtain ⟨i,rfl⟩ := rep _ (List.mem_toFinset.mp mi)
    obtain ⟨j,rfl⟩ := rep _ (List.mem_toFinset.mp ni)
    simpa only [on] using rain a i j (fun eq => ne (congrArg _ eq)) ma na
  · intro m hm nz
    obtain ⟨i,rfl⟩ := rep _ hm
    exact on _ ▸ carried i nz
  · exact crossNZ
  · intro e he m hm meet
    obtain ⟨i,rfl⟩ := rep _ hm
    simpa only [on] using point e he i (points i ▸ meet)
  · intro e he m hm
    obtain ⟨mi,ma⟩ := mem_filter.mp hm
    obtain ⟨i,rfl⟩ := rep _ (List.mem_toFinset.mp mi)
    simpa only [on] using anchor e he i ma
  · exact bip

end EFLK8Index
