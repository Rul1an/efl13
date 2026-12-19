module
public import EFL13.M33Three.QuadNineColdJoin
public import EFL13.M33Three.QuadNinePointTwo
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Cells
open Stripe3.Two
theorem Quad.dimsTwo (S : Quad F L) (total : count F 3 = 17) (n : (outer F L).card = 2)
    (P : Order4 F L) (i : Fin 4) : (P.R i).card = if i = 3 then 3 else 4 := by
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
  rw [P.size S]
  change f i = _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    split <;> omega

theorem Quad.shortTwo (S : Quad F L) (total : count F 3 = 17) (n : (outer F L).card = 2)
    (tables : Grids) : Colorable F := by
  by_contra fail
  have hub := (S.lanes fail).resolve_left (fun weak => by have := weak.1; omega)
  obtain ⟨x,_,two,_,gap,_⟩ := hub
  obtain ⟨σ,y,z,t⟩ := S.pivotTwo n two
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sizes (i : Fin 4) : (R i).card = if i = 3 then 3 else 4 := by
    unfold R
    rw [send_size,S.dimsTwo total n P i]
  have sub (i : Fin 4) : R i ⊆ net firstNine (model left3) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y,← t]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg (model left3) 0 := by
    rw [← t,← z,deg_send]
    simp only [R,support_send]
    exact lt_of_le_of_lt (S.usedRows P x) gap

  have cost : deg (model left3) 0 = 2 := by decide +kernel
  obtain ⟨c,w,k⟩ := setReady tables R (fun i => ⟨rows i,sizes i,sub i⟩) dis (by omega)
  change Works firstNine (model left3) c at w
  rw [← y,← t] at w
  have large (a : Point) (ha : a ∈ L) : 3 ≤ r F L a := by
    have d := S.dimsTwo total n P (P.index a)
    rw [P.size S,P.back a ha] at d
    split at d <;> omega
  apply fail
  apply S.fromShelf large
  refine ⟨_,8,pullWorks w,?_⟩
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f
end EFL13M33Three.QuadNine
