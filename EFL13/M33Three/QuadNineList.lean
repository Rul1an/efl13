module
public import EFL13.M33Three.QuadNinePeel
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def partitions : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | k+1,m =>
    ((gen [] 9 2 m).filter (fun t => t.testBit (pivot m))).flatMap fun t =>
      (partitions k (m ^^^ t)).map (fun r => t :: r)
def allRows (k : ℕ) := (gen [] 9 (2*k) 511).flatMap (partitions k)

theorem partitions_cover (k : ℕ) (R : Family) (h : Row firstNine R) (size : R.card = k) :
    ∃ r ∈ partitions k (mask (support R)), R.image mask = r.toFinset ∧ r.length = k := by
  induction k generalizing R with
  | zero =>
    rw [card_eq_zero.mp size]
    exact ⟨[],by simp [partitions],by simp,rfl⟩
  | succ k ih =>
    have pos : (support R).Nonempty := card_pos.mp (by rw [h.card,size];omega)
    obtain ⟨x,hx,pv⟩ := firstVertex h.subset pos
    obtain ⟨e,he,i⟩ := mem_biUnion.mp hx
    have sub : e ⊆ support R := fun _ hz => mem_biUnion.mpr ⟨e,he,hz⟩
    have edge := genNine (h.size e he) sub h.subset
    obtain ⟨r,hr,eq,count⟩ := ih (R.erase e) (h.erase e) (by rw [card_erase_of_mem he,size];omega)
    refine ⟨mask e :: r,?_,?_,by simp [count]⟩
    · rw [partitions]
      apply List.mem_flatMap.mpr
      refine ⟨mask e,List.mem_filter.mpr ⟨edge,?_⟩,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
      · rw [pv]
        exact (bit_mask _ _).mpr i
      · rw [h.peel he];exact hr
    · conv => lhs;rw [← insert_erase he]
      rw [image_insert,eq,List.toFinset_cons]

theorem allRows_cover (k : ℕ) (R : Family) (h : Row firstNine R) (size : R.card = k) :
    ∃ r ∈ allRows k, R.image mask = r.toFinset ∧ r.length = k := by
  obtain ⟨r,hr,d⟩ := partitions_cover k R h size
  have g := genNine (k := 2*k) (h.card.trans (by rw [size])) h.subset (Subset.rfl : firstNine ⊆ firstNine)
  rw [firstMask] at g
  exact ⟨r,List.mem_flatMap.mpr ⟨_,g,hr⟩,d⟩
end EFL13M33Three.QuadNine
