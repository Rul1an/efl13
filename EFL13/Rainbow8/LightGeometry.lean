module
public import EFL13.Rainbow8.LightBridge
public import EFL13.Rainbow8.Sparse
@[expose] public section

namespace EFLRainbow8
open Finset EFLOuter8 EFL13Completion EFLNextDec10 EFL13Geometry

def lightAnchors (k : Nat → Fin 6) := univ.filter fun i => (assigned k i).card = 1

theorem three_light_count (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (many : 3 ≤ (lightAnchors k).card) : count (keyFamily edges k) 3 ≤ 11 := by
  have bound (i) : (assigned k i).card ≤ 4 := by
    obtain ⟨row,hr,sub⟩ := extend (assigned k i) (fun _ hm => List.mem_toFinset.mp (mem_filter.mp hm).1) (by
      intro a ha b hb
      obtain ⟨aa,ka⟩ := mem_filter.mp ha
      obtain ⟨bb,kb⟩ := mem_filter.mp hb
      by_cases eq : a=b
      · simp [eq,compatible]
      · have nz : k a ≠ 0 := ka ▸ (by decide +kernel : ∀ j, digit j ≠ 0) i
        simp [compatible,incident,legal a (List.mem_toFinset.mp aa) b (List.mem_toFinset.mp bb) eq nz (ka.trans kb.symm)])
    have sz : ∀ row ∈ perfects, row.2.toFinset.card = 4 := by decide +kernel
    exact (card_le_card (fun m hm => List.mem_toFinset.mpr (sub m hm))).trans (sz row hr).le
  let S := lightAnchors k
  have inside : ∑ i ∈ S, (assigned k i).card = S.card := by
    calc
      _ = ∑ _i ∈ S, 1 := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      _ = S.card := by simp
  have outside : ∑ i ∈ univ \ S, (assigned k i).card ≤ (univ \ S).card * 4 := by
    calc
      _ ≤ ∑ _i ∈ univ \ S, 4 := sum_le_sum (fun i _ => bound i)
      _ = _ := by simp
  have total := total_triples k
  have partition := sum_sdiff (f := fun i => (assigned k i).card) (subset_univ S)
  have size := card_sdiff_of_subset (subset_univ S)
  have five : (univ : Finset (Fin 5)).card = 5 := rfl
  have small : S.card ≤ 5 := (card_le_card (subset_univ S)).trans five.le
  change 3 ≤ S.card at many
  omega

def remainingLight (k : Nat → Fin 6) : Prop :=
  (∃ i, (assigned k i).card = 0) ∨ (3 ≤ (lightAnchors k).card ∧ count (keyFamily edges k) 3 ≤ 11)

theorem key_light (remaining : ∀ k, Restricted 0 (edges.map k) → LL.Space (keyFamily edges k) →
    PendingAfter36 (keyFamily edges k) → overloaded k → Sparse k → count (keyFamily edges k) 3 ≤ 17 →
    remainingLight k → Colorable (keyFamily edges k)) : CanonicalOK space68 := by
  apply key_sparse
  intro k valid g pending overflow sp n
  have own := all_owner inAtlas k g
  have legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0 :=
    fun m hm n hn => disjoint_digits (all_bound space68 inAtlas) g own hm hn
  by_cases unused : ∃ i, (assigned k i).card = 0
  · exact remaining k valid g pending overflow sp n (Or.inl unused)
  · by_cases few : (lightAnchors k).card ≤ 2
    · exact EFLK8Light.light k legal (fun i => Nat.pos_of_ne_zero (fun e => unused ⟨i,e⟩)) few
    · have h : 3 ≤ (lightAnchors k).card := by omega
      exact remaining k valid g pending overflow sp n (Or.inr ⟨h,three_light_count k legal h⟩)
end EFLRainbow8
