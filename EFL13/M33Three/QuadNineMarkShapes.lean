module
public import EFL13.M33Three.QuadNineMarkMass
public import EFL13.M33Three.QuadNineMarkFinish
public import EFL13.M33Three.QuadNineDuoFive
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion Walk8
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
open EFLOuter (mask bit_mask)
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}

open EFL13M33Three.Vacancy (deg)
def Tail4432 (P : Order4 F L) := ∀ i, (P.R i).card = if i < 2 then 4 else if i = 2 then 3 else 2

theorem Quad.thirteenAnchored (S : Quad F L) (total : count F 3 = 13 + (outer F L).card)
    (P : Order4 F L) : (∀ i, (P.R i).card = if i=3 then 1 else 4) ∨ ThreeShort.Shape P ∨ Tail4432 P := by
  let f (i : Fin 4) := r F L (P.anchor i).val
  have mass : (∑ i, f i) = ∑ x ∈ L, r F L x := by
    refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
      (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  rw [rows] at mass
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at mass
  change f 0 + f 1 + f 2 + f 3 = _ at mass
  rw [S.tally] at total
  have a : f 0 ≤ 4 := (S.row _ (P.anchor 0).property).1
  have b : f 1 ≤ f 0 := P.sorted (by decide : (0 : Fin 4) ≤ 1)
  have c : f 2 ≤ f 1 := P.sorted (by decide : (1 : Fin 4) ≤ 2)
  have d : f 3 ≤ f 2 := P.sorted (by decide : (2 : Fin 4) ≤ 3)

  by_cases one : f 3 = 1
  · left
    intro i
    rw [P.size S]
    change f i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      split_ifs <;> omega
  by_cases middle : f 3 = 3
  · right
    left
    intro i
    rw [P.size S]
    change f i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      split_ifs <;> omega
  · right
    right
    intro i
    rw [P.size S]
    change f i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      split_ifs <;> omega

theorem Quad.fivePair (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 5) {M N : Line}
    (m : M ∈ outer F L) (h : N ∈ outer F L) (ne : M ≠ N) (d : Disjoint M N)
    (fail : ¬Colorable F) (P : Order4 F L) : Tail4432 P := by
  obtain ⟨H,z⟩ := Duo.splitFive n m h ne d
  rcases S.thirteenAnchored (by omega) P with l|l|l
  · obtain ⟨B⟩ := Fork.R.Setup.make S P 1 (by decide) l H z
    exact (fail B.complete).elim
  · exact (fail (ThreeShort.Mark.threeShort S P l H z.good)).elim
  exact l

theorem Quad.fiveWithBank (S : Quad F L) (total : count F 3 = 18)
    (n : (outer F L).card = 5) (bank : Bank8 6 Stripe3.Z512.roots) (fail : ¬Colorable F) :
    (∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ Disjoint M N) ∧ ∀ P : Order4 F L, Tail4432 P := by
  obtain ⟨t,g,σ,y,lab⟩ := stage5 S _ (Subset.rfl : outer F L ⊆ outer F L) n
  rcases splitLev5 t g with rfl|⟨a,u,b,v,ne,d⟩
  · have ls : Stripe3.Listed (send σ (outer F L)) Stripe3.Z512.roots := by
      simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
    have := S.tally
    exact (fail (S.viaMass (by decide : 6 ≤ 8) (by omega) y ls bank)).elim
  have pick (i) (m : i ∈ t) : ∃ M ∈ outer F L, mask (M.map σ) = i := by
    apply mem_image.mp
    rw [show (outer F L).image (fun M => mask (M.map σ)) = t.toFinset from lab]
    exact List.mem_toFinset.mpr m
  obtain ⟨M,m,rfl⟩ := pick a u
  obtain ⟨N,h,rfl⟩ := pick b v
  have diff : M ≠ N := fun eq => ne (by rw [eq])
  have apart : Disjoint M N := by
    refine disjoint_left.mpr fun x p q => ?_
    have test : (mask (M.map σ) &&& mask (N.map σ)).testBit (σ x).val = true := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(bit_mask _ _).mpr (mem_map_of_mem σ p),(bit_mask _ _).mpr (mem_map_of_mem σ q)⟩
    simp [d] at test
  exact ⟨⟨M,m,N,h,diff,apart⟩,S.fivePair total n m h diff apart fail⟩

end EFL13M33Three.QuadNine
