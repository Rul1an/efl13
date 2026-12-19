module
public import EFL13.M33Three.FreeTransport
@[expose] public section

namespace EFL13M33Three.MaskCompletion
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

def pairs := points.flatMap fun a => ((points.filter (a < ·)).map fun b => mask a ||| mask b)
def filled (fixed : List Nat) := fixed ++ pairs.filter (fun m => fixed.all (fun l => m &&& l != m))
private theorem pair_sizes : pairs.all (fun m => decide (m < 8192 ∧ (line m).card = 2)) = true := by decide +kernel
private theorem pair_cover : ∀ x y : Fin 13, x ≠ y →
    pairs.any (fun m => decide (line m = {x,y})) = true := by decide +kernel
private theorem mem_decoded {L : Line} {ls : List Nat} : L ∈ decoded ls ↔ ∃ m ∈ ls, line m = L := by simp [decoded]
private theorem bits_subset {m a : Nat} (small : m < 8192) :
    m &&& a = m ↔ line m ⊆ line a := by
  constructor
  · intro eq x hx
    have bit := mem_line.mp hx
    rw [← eq,Nat.testBit_and] at bit
    exact mem_line.mpr (Bool.and_eq_true_iff.mp bit).2
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases h : m.testBit i = true
    · have lt : i < 13 := by
        by_contra! hi
        have bound : m < 2^i := lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
        rw [Nat.testBit_lt_two_pow bound] at h
        contradiction
      have ha := mem_line.mp (sub (show (⟨i,lt⟩ : Fin 13) ∈ line m from mem_line.mpr h))
      simp [h,ha]
    · simp [Bool.eq_false_iff.mpr h]


/-- Computing all uncovered pairs in masks gives the exact physical pair completion,
regardless of the number or ordering of the fixed lines. -/
theorem physical (fixed : List Nat) : decoded (filled fixed) = completion (decoded fixed) := by
  ext L
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_decoded.mp h
    rcases List.mem_append.mp hm with old | new
    · exact subset_completion _ (mem_decoded.mpr ⟨m,old,rfl⟩)
    obtain ⟨pair,allowed⟩ := List.mem_filter.mp new
    obtain ⟨small,size⟩ := of_decide_eq_true (List.all_eq_true.mp pair_sizes m pair)
    apply mem_union_right _ (mem_missing.mpr ⟨size,?_⟩)
    intro K hK sub
    obtain ⟨k,hk,rfl⟩ := mem_decoded.mp hK
    have ban := List.all_eq_true.mp allowed k hk
    simp [(bits_subset small).mpr sub] at ban
  · intro h
    rcases mem_union.mp h with old | new
    · obtain ⟨m,hm,rfl⟩ := mem_decoded.mp old
      exact mem_decoded.mpr ⟨m,List.mem_append_left _ hm,rfl⟩
    obtain ⟨size,unused⟩ := mem_missing.mp new
    obtain ⟨x,y,diff,eq⟩ := card_eq_two.mp size
    obtain ⟨m,pair,repr⟩ := List.any_eq_true.mp (pair_cover x y diff)
    have rep : line m = L := (of_decide_eq_true repr).trans eq.symm
    have small := (of_decide_eq_true (List.all_eq_true.mp pair_sizes m pair)).1
    apply mem_decoded.mpr ⟨m,List.mem_append_right _ (List.mem_filter.mpr ⟨pair,?_⟩),rep⟩
    apply List.all_eq_true.mpr
    intro k hk
    have ne : m &&& k ≠ m := by
      intro id
      exact unused _ (mem_decoded.mpr ⟨k,hk,rfl⟩) (rep ▸ (bits_subset small).mp id)
    simpa using ne

theorem transfer {F K : Family} (σ : Equiv.Perm (Fin 13)) (fixed : List Nat)
    (lin : Linear F) (sz : ∀ L ∈ F, 2 ≤ L.card) (inc : K ⊆ F)
    (ex : ∀ L ∈ F, 3 ≤ L.card → L ∈ K) (normal : permFamily σ K = decoded fixed)
    {k : Nat} (paint : EFLCritical.Colorable (decoded (filled fixed)) k) : EFLCritical.Colorable F k := by
  rw [physical] at paint
  apply FreeColour.from_long σ lin sz inc ex (covers_completion _) _ paint
  intro L h3
  rw [normal]
  refine ⟨fun h => subset_completion _ h,?_⟩
  intro h
  rcases mem_union.mp h with old | new
  · exact old
  · have := (mem_missing.mp new).1
    omega
end EFL13M33Three.MaskCompletion
