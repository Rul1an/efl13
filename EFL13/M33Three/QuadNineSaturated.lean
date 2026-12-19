module
public import EFL13.M33Three.QuadNineQuartet
public import EFL13.M33Three.QuadNineNextFinish
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000
variable {F : Family} {L : Line}
theorem Quad.saturatedThree (S : Quad F L) (n : (outer F L).card ≤ 4)
    (upper : count F 3 ≤ 19) (hits : 3 ≤ (saturated F L).card) : Colorable F := by
  obtain ⟨P⟩ := S.order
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
  have a : f 0 ≤ 4 := (S.row _ (P.anchor 0).property).1
  have b : f 1 ≤ f 0 := P.sorted (by decide : (0 : Fin 4) ≤ 1)
  have c : f 2 ≤ f 1 := P.sorted (by decide : (1 : Fin 4) ≤ 2)
  have d : f 3 ≤ f 2 := P.sorted (by decide : (2 : Fin 4) ≤ 3)

  have sat : f 2 = 4 := by
    by_contra v
    have low : (saturated F L).card ≤ (Finset.range 2).card := by
      apply card_le_card_of_injOn (fun x => (P.index x).val)
      · intro x h
        obtain ⟨m,k⟩ := mem_filter.mp h
        apply mem_range.mpr
        by_contra! no
        have le : (2 : Fin 4) ≤ P.index x := no
        have p : f (P.index x) ≤ f 2 := P.sorted le
        have j : f (P.index x) = 4 := by unfold f; rw [P.back _ m,k]
        omega
      exact fun _ h _ g eq => P.unique (mem_filter.mp h).1 (mem_filter.mp g).1 (Fin.ext eq)
    rw [card_range] at low
    omega
  by_cases small : f 3 ≤ 2
  · apply S.threeFull n P (f 3) small
    intro i
    rw [P.size S]
    change f i = _
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      split <;> omega
  exact S.dense readyThree (by rw [S.tally]; omega) n upper

theorem Quad.onlyEvenFour (S : Quad F L) (total : count F 3 = 18) (n : (outer F L).card = 4)
    (even : ∀ P : Order4 F L, EvenEnd P → Colorable F) : Colorable F := by
  obtain ⟨P⟩ := S.order
  rcases S.fourteenAnchored (by omega) P with l|r
  · exact S.shortFour n P l
  exact even P r

end EFL13M33Three.QuadNine
