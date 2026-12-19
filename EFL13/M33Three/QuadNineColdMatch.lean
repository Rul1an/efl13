module
public import EFL13.M33Three.QuadNineRowsTwo
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open EFLOuter (bit_mask)
def smaller := (((allRows 3).filter (fun r => r.all (allowed roots))).map (record D)).reverse
theorem tripleSizes : ∀ M ∈ model left3, M.card = 3 := by
  intro M m
  simp only [model,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> decide +kernel
theorem shortMatch {R : Family} (h : Row firstNine R)
    (size : R.card = 3) (sub : R ⊆ net firstNine (model left3)) :
    ∃ v ∈ smaller, Matches D R v := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 3 R h size
  have allowedAll : r.all (allowed roots) = true := by
    apply List.all_eq_true.mpr
    intro e he
    have j := List.mem_toFinset.mpr he
    rw [← eq] at j
    obtain ⟨M,n,rfl⟩ := mem_image.mp j
    rcases mem_union.mp (sub n) with t|t
    · have h3 := tripleSizes _ t
      have := h.size M n
      omega
    · exact avoids ls (mem_filter.mp t).2
  refine ⟨record D r,List.mem_reverse.mpr (List.mem_map.mpr
    ⟨r,List.mem_filter.mpr ⟨m,allowedAll⟩,rfl⟩),?_⟩
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · have iff0 : r.any (fun m => m.testBit 0) = true ↔ (0 : Point) ∈ support R := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ma,bit⟩
        have j := List.mem_toFinset.mpr ma
        rw [← eq] at j
        obtain ⟨M,n,rfl⟩ := mem_image.mp j
        exact mem_biUnion.mpr ⟨M,n,(bit_mask M 0).mp bit⟩
      · intro i
        obtain ⟨M,n,e⟩ := mem_biUnion.mp i
        exact ⟨mask M,List.mem_toFinset.mp (eq ▸ mem_image_of_mem mask n),(bit_mask M 0).mpr e⟩
    simp only [record,iff0]
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := D) (r := r) z).1


theorem fullMatch {R : Family} (h : Row firstNine R)
    (size : R.card = 4) (sub : R ⊆ net firstNine (model left3)) :
    ∃ v ∈ rs, Matches D R v := by
  rw [← indexOK]
  exact match_ticket D ls tripleSizes h size sub
theorem fixedMatch {R : Family} {r : List ℕ} (h : Listed R r) : Matches D R (record D r) := by
  have eq : R.image mask = r.toFinset := h
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · have iff0 : r.any (fun m => m.testBit 0) = true ↔ (0 : Point) ∈ support R := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ma,bit⟩
        have j := List.mem_toFinset.mpr ma
        rw [← eq] at j
        obtain ⟨M,n,rfl⟩ := mem_image.mp j
        exact mem_biUnion.mpr ⟨M,n,(bit_mask M 0).mp bit⟩
      · intro i
        obtain ⟨M,n,e⟩ := mem_biUnion.mp i
        exact ⟨mask M,List.mem_toFinset.mp (eq ▸ mem_image_of_mem mask n),(bit_mask M 0).mpr e⟩
    simp only [record,iff0]
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := D) (r := r) z).1


end EFL13M33Three.QuadNine.Stripe3.Two
