module
public import EFL13.M33Three.QuadNineDuoBroad
public import EFL13.M33Three.QuadNineStage5Y
public import EFL13.M33Three.QuadNineZ512Done
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion Walk8
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
open EFLOuter (mask bit_mask)
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}

set_option synthInstance.maxSize 4000 in
theorem splitLev5 : ∀ t ∈ lev5, t = Stripe3.Z512.roots ∨
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a &&& b = 0 := by
  decide +kernel

theorem Quad.paintFiveApart (S : Quad F L) (total : count F 3 = 19)
    (n : (outer F L).card = 5) {M N : Line}
    (m : M ∈ outer F L) (h : N ∈ outer F L) (ne : M ≠ N) (d : Disjoint M N) :
    Colorable F := by
  obtain ⟨H,p⟩ := Duo.splitFive n m h ne d
  obtain ⟨P⟩ := S.order
  rcases S.fourteenAnchored (by omega) P with l|l
  · obtain ⟨B⟩ := Fork.R.Setup.make S P 2 (by decide) l H p
    exact B.complete
  exact Duo.evenWithPalette S P l H p.good

theorem Quad.fiveAtNineteen (S : Quad F L) (total : count F 3 = 19)
    (n : (outer F L).card = 5) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage5 S _ (Subset.rfl : outer F L ⊆ outer F L) n
  rcases splitLev5 t g with rfl|⟨a,u,b,v,ne,d⟩
  · have one : Stage F L 5 [Stripe3.Z512.roots] := by
      intro D sub sz
      have eq := eq_of_subset_of_card_le sub (by omega)
      subst D
      exact ⟨_,List.mem_singleton_self _,σ,y,lab⟩
    apply S.viaStage total n (by decide) one
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact Stripe3.Z512.solved
  have pick (i) (m : i ∈ t) : ∃ M ∈ outer F L, mask (M.map σ) = i := by
    apply mem_image.mp
    rw [show (outer F L).image (fun M => mask (M.map σ)) = t.toFinset from lab]
    exact List.mem_toFinset.mpr m
  obtain ⟨M,m,rfl⟩ := pick a u
  obtain ⟨N,h,rfl⟩ := pick b v
  apply S.paintFiveApart total n m h (fun eq => ne (by rw [eq]))
  refine disjoint_left.mpr fun x p q => ?_
  have test : (mask (M.map σ) &&& mask (N.map σ)).testBit (σ x).val = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(bit_mask _ _).mpr (mem_map_of_mem σ p),(bit_mask _ _).mpr (mem_map_of_mem σ q)⟩
  simp [d] at test

end EFL13M33Three.QuadNine
