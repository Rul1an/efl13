module
public import EFL13.M33Three.ReciprocalTwoBatchBankRoute
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion Walk8 Mono39
open EFL13Geometry (Family Linear Covers count)
open EFL13M33Three.Vacancy (outer)
open EFLOuter (mask mask_injective bit_mask)
set_option maxHeartbeats 5600000

def collisions (r : Rep) : Bool :=
  r.any fun u => r.any fun v => u != v && (u &&& v) != 0

def c2 := lev2.filter collisions
def c3 := lev3.filter collisions

theorem smallLists : c2 = [[352,400]] ∧
    c3 = [[14,352,400],[152,352,388],[200,336,416],[268,352,400]] ∧
    c2.length + c3.length + lev4.length + lev5.length + lev6.length = 69 := by
  decide +kernel

variable {F : Family} {L : Line}
theorem retainCross {s : ℕ} {layer : Layer} (base : Stage F L s layer)
    (n : (outer F L).card = s) (h : Crossing F L) :
    Stage F L s (layer.filter collisions) := by
  intro D sub card
  have eq := eq_of_subset_of_card_le sub (le_of_eq (n.trans card.symm))
  subst D
  obtain ⟨r,m,σ,y,lab⟩ := base _ (Subset.rfl : outer F L ⊆ outer F L) n
  refine ⟨r,List.mem_filter.mpr ⟨m,?_⟩,σ,y,lab⟩
  obtain ⟨M,a,N,b,ne,meet⟩ := h
  have inside {A : Line} (p : A ∈ outer F L) : mask (A.map σ) ∈ r := by
    apply List.mem_toFinset.mp
    rw [← show (outer F L).image (fun T => mask (T.map σ)) = r.toFinset from lab]
    exact mem_image.mpr ⟨A,p,rfl⟩
  refine List.any_eq_true.mpr ⟨_,inside a,List.any_eq_true.mpr ⟨_,inside b,?_⟩⟩
  simp only [Bool.and_eq_true,bne_iff_ne]
  refine ⟨fun e => ne (map_injective σ (mask_injective e)),?_⟩
  intro empty
  obtain ⟨p,pm,pn⟩ := not_disjoint_iff.mp meet
  exact Stripe3.clash empty ((bit_mask _ (σ p)).mpr (mem_map.mpr ⟨p,pm,rfl⟩))
    ((bit_mask _ (σ p)).mpr (mem_map.mpr ⟨p,pn,rfl⟩))

theorem smallBanks (two : MaxBank 2 c2) (three : MaxBank 3 c3) : ShortCross := by
  apply shortOfTwoThree
  · intro Q A S n h b
    exact S.viaOddMax (by omega) n (retainCross (stage2 S) n h) two
  · intro Q A S n h b
    exact S.viaOddMax (by omega) n (retainCross (stage3 S) n h) three

theorem fiveBanks (two : MaxBank 2 c2) (three : MaxBank 3 c3)
    (large : SharedBanks) (S : Quad F L) (bound : count F 3 ≤ 17) : Colorable F :=
  close_cross (bankRoute large (smallBanks two three)) S bound

end EFL13M33Three.QuadNine
