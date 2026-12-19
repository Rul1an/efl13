module
public import EFL13.Outer8.LocalDegree
public import EFL13.Outer8Keys.Seven
@[expose] public section
namespace EFLOuter8Keys
open EFLOuter8 EFLMask EFLRestColours Finset
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem short_of_limits {n : Nat × List Nat} (hn : n ∈ lowSpaces) (key : Nat → Fin 6)
    (lim : Limits n.2 key) : ∀ M ∈ rawFamily (lineMasks n.2 (pack n.2 key)), M ≠ base → M.card ≤ 4 := by
  intro M hm ne
  rcases (raw_cases _ (bounded n hn) key M).mp hm with eq | ⟨l,h,rfl⟩ | ⟨a,x,_,rfl⟩
  · exact (ne eq).elim
  · rw [card_lifted];exact lim.size l h
  · rw [cross_size];decide
theorem cover14 : KeyOK (14,[7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80]) := by
  intro key F own g pending
  let n : Nat × List Nat := (14,[7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80])
  have hn : n ∈ lowSpaces := by decide +kernel
  have lim : Limits n.2 key := limits hn key _ (base_mem _ _) own pending
  apply from_masks (bounded n hn) key rfl g (base_mem _ _) (short_of_limits hn key lim) own [76, 146] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fix := unmarked_large lim (q := 225) (by decide +kernel) (by decide +kernel)
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  all_goals exact ⟨by decide +kernel,fix _ (by decide +kernel) (by decide +kernel)⟩
theorem cover18 : KeyOK (18,[7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136]) := by
  intro key F own g pending
  let n : Nat × List Nat := (18,[7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136])
  have hn : n ∈ lowSpaces := by decide +kernel
  have lim : Limits n.2 key := limits hn key _ (base_mem _ _) own pending
  apply from_masks (bounded n hn) key rfl g (base_mem _ _) (short_of_limits hn key lim) own [7, 240] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fix := unmarked_large lim (q := 240) (by decide +kernel) (by decide +kernel)
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  all_goals exact ⟨by decide +kernel,fix _ (by decide +kernel) (by decide +kernel)⟩
theorem cover21 : KeyOK (21,[7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48]) := by
  intro key F own g pending
  let n : Nat × List Nat := (21,[7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48])
  have hn : n ∈ lowSpaces := by decide +kernel
  have lim : Limits n.2 key := limits hn key _ (base_mem _ _) own pending
  apply from_masks (bounded n hn) key rfl g (base_mem _ _) (short_of_limits hn key lim) own [7, 168] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fix := unmarked_large lim (q := 212) (by decide +kernel) (by decide +kernel)
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  all_goals exact ⟨by decide +kernel,fix _ (by decide +kernel) (by decide +kernel)⟩
theorem cover37 : KeyOK (37,[7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136]) := by
  intro key F own g pending
  let n : Nat × List Nat := (37,[7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136])
  have hn : n ∈ lowSpaces := by decide +kernel
  have lim : Limits n.2 key := limits hn key _ (base_mem _ _) own pending
  apply from_masks (bounded n hn) key rfl g (base_mem _ _) (short_of_limits hn key lim) own [] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp

def fourIds : List Nat := [14,18,21,37]
def remaining18 := rest.filter (fun n => !(fourIds.contains n.1))
theorem count_remaining18 : remaining18.length = 18 ∧ (remaining18.map Prod.fst).Nodup := by decide +kernel
theorem four_more (h : ∀ n ∈ remaining18, KeyOK n) : ∀ n ∈ rest, KeyOK n := by
  intro n hn
  by_cases old : n.1 ∈ fourIds
  · have hs : n ∈ rest.filter (fun n => fourIds.contains n.1) := List.mem_filter.mpr ⟨hn,by simpa using old⟩
    have exactList : rest.filter (fun n => fourIds.contains n.1) = [(14,[7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80]),(18,[7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136]),(21,[7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48]),(37,[7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136])] := by decide +kernel
    rw [exactList] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact cover14
    · exact cover18
    · exact cover21
    · exact cover37
  · exact h n (List.mem_filter.mpr ⟨hn,by simpa using old⟩)
end EFLOuter8Keys
