module
public import EFL13.Rainbow8.TwoPerAnchor
public import EFL13.Rainbow8.Key68
@[expose] public section
namespace EFLRainbow8
set_option maxRecDepth 8192
open Finset EFLOuter8 EFL13Geometry EFL13Completion EFLNextDec10
def Sparse (k : Nat → Fin 6) := ∃ i, (assigned k i).card ≤ 1

theorem total_triples (k : Nat → Fin 6) :
    count (keyFamily edges k) 3 ≤ ∑ i : Fin 5, (assigned k i).card := by
  let A := univ.biUnion (assigned k)
  have sub : (keyFamily edges k).filter (fun M => M.card=3) ⊆ A.image (fun m => lifted m (k m)) := by
    intro M h
    obtain ⟨mf,sz⟩ := mem_filter.mp h
    rcases (raw_cases edges (by decide +kernel) k M).mp mf with rfl | ⟨m,hm,rfl⟩ | ⟨a,x,_,rfl⟩
    · exact absurd sz (by decide +kernel)
    · have hsize : ∀ m ∈ edges, (EFLMask.decode 8 m).card = 2 := by decide +kernel
      have nz : k m ≠ 0 := by
        intro z
        rw [card_lifted,weight,hsize m hm,z] at sz
        simp at sz
      obtain ⟨a,ka⟩ := (by decide +kernel : ∀ c : Fin 6, c ≠ 0 → ∃ a : Fin 5, c = digit a) _ nz
      exact mem_image.mpr ⟨m,mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨List.mem_toFinset.mpr hm,ka⟩⟩,rfl⟩
    · rw [cross_size] at sz; omega
  exact ((card_le_card sub).trans card_image_le).trans (card_biUnion_le)

theorem sparse_count (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (sparse : Sparse k) : count (keyFamily edges k) 3 ≤ 17 := by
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
  obtain ⟨i,small⟩ := sparse
  have le : ∑ j ∈ (univ.erase i), (assigned k j).card ≤ ∑ _j ∈ (univ.erase i), 4 := sum_le_sum (fun j _ => bound j)
  have all := sum_erase_add univ (fun j => (assigned k j).card) (mem_univ i)
  have size : (univ.erase i).card = 4 := by simp
  simp only [sum_const,nsmul_eq_mul,size] at le
  have t := total_triples k
  omega

theorem key_sparse (remaining : ∀ k, Restricted 0 (edges.map k) → LL.Space (keyFamily edges k) →
    PendingAfter36 (keyFamily edges k) → overloaded k → Sparse k → count (keyFamily edges k) 3 ≤ 17 →
    Colorable (keyFamily edges k)) : CanonicalOK space68 := by
  apply key68
  intro k valid g pending overflow
  have own := all_owner inAtlas k g
  have legal : ∀ m ∈ edges, ∀ n ∈ edges, m≠n → k m ≠ 0 → k m=k n → m &&& n=0 :=
    fun m hm n hn => disjoint_digits (all_bound space68 inAtlas) g own hm hn
  by_cases sp : Sparse k
  · exact remaining k valid g pending overflow sp (sparse_count k legal sp)
  · apply two_per_anchor k legal
    intro i
    exact Nat.le_of_not_gt (fun h => sp ⟨i,by omega⟩)
end EFLRainbow8
