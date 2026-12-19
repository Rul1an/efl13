module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPilot4Intro
public import EFL13.M33Three.ReciprocalTwoBatchLongDoubles
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Doubles
open Finset LL NineRows
open OddTwo.Small (col colour)
open EFLOuter (mask)
set_option maxHeartbeats 4200000
def present (r : Rep) (w : ℕ) (u : Shade) (m : ℕ) : Bool :=
  (decide (m < 8192 ∧ EFLMask.decode 13 m ⊆ firstNine ∧
     (EFLMask.decode 13 m).card = 2) && col w m != u) &&
    r.all fun j => decide (¬ EFLMask.decode 13 m ⊆ EFLMask.decode 13 j)

theorem present_mem {r : Rep} {w m : ℕ} {u : Shade} (ok : present r w u m = true) :
    EFLMask.decode 13 m ∈ singles (base r) (colour w) u ∧ mask (EFLMask.decode 13 m) = m := by
  simp only [present,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at ok
  obtain ⟨⟨⟨low,sub,sz⟩,fresh⟩,avoid⟩ := ok
  have eq : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) low
  refine ⟨mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩),sz,?_⟩,eq⟩
  · intro M h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact avoid _ hj
  simpa only [colour,eq] using fresh

theorem manyFast {r : Rep} {w m n : ℕ} {u : Shade} (ne : m ≠ n)
    (a : present r w u m = true) (b : present r w u n = true) :
    2 ≤ (singles (base r) (colour w) u).card := by
  obtain ⟨i,hi⟩ := present_mem a
  obtain ⟨j,hj⟩ := present_mem b
  exact one_lt_card.mpr ⟨_,i,_,j,fun h => ne (hi.symm.trans ((congrArg mask h).trans hj))⟩
end EFL13M33Three.QuadNine.OddThree.LongRows.Doubles

