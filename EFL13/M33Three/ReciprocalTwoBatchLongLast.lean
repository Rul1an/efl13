module
public import EFL13.M33Three.ReciprocalTwoBatchLongWide
public import EFL13.M33Three.ReciprocalTwoBatchLongFull
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option autoImplicit false

def LastTriple : Prop :=
  ∀ {F : Family} {L : Line}, Quad F L → count F 3 = 17 → (outer F L).card = 5 →
    ∀ P : Order4 F L, (∀ i, (P.R i).card = if i = 3 then 0 else 4) → Colorable F

theorem atSeventeen (bank : LongTables lev5) (special : LastTriple) :
    AtCross 17 5 := by
  intro F L S total n _
  have stage := stage5 S
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have size (i : Fin 4) : (R i).card = r F L (P.anchor i).val := by
    unfold R
    rw [send_size,P.size S]
  have cnt : mass R = (Anc F L).card := by
    have eq : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
      refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
        (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
      exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
    have tally : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    exact eq.trans tally
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  have tally := S.tally
  have sorted : Antitone (fun i => (R i).card) := by
    intro i j ij
    simp only [size]
    exact P.sorted ij

  have three : (send σ (outer F L)).card = 5 := by rw [send_size,n]
  have mm : mass R = 17 - 5 := by omega
  by_cases short : (R 2).card ≤ 3
  · by_contra fail
    have valid : ValidRows (send σ (outer F L)) R := ⟨rows,sub,dis⟩
    have lift : Nonempty (OddTwo.Plan ((outside L).map σ) (send σ (outer F L)) R) := by
      rw [y]
      obtain ⟨lin,tab⟩ := bank t g _ ls tr
      exact solveFive tr (by omega) lin valid sorted (by omega) short tab
    obtain ⟨D⟩ := lift
    obtain ⟨D'⟩ := OddTwo.Plan.pull (A := P.R) (σ := σ) D
    exact fail (D'.finish S)
  have u : (R 0).card ≤ 4 := by
    rw [size]
    exact (S.row _ (P.anchor 0).property).1
  have a : (R 1).card ≤ (R 0).card := sorted (by decide : (0 : Fin 4) ≤ 1)
  have b : (R 2).card ≤ (R 1).card := sorted (by decide : (1 : Fin 4) ≤ 2)
  unfold mass at mm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at mm
  change (R 0).card + (R 1).card + (R 2).card + (R 3).card = 17 - 5 at mm
  apply special S total n P
  intro i
  have eq : (P.R i).card = (R i).card := by unfold R; rw [send_size]
  rw [eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    split <;> omega



theorem smallLast (three : LongTables c3)
    (fourSmall : OddFour.Input) (four : LongTables lev4)
    (fiveSmall : SevenPalette lev5 OddFive.readyFull) (five : LongTables lev5)
    (last : LastTriple) (six : MaxBank 6 Step27.tail6) : AboveSmall :=
  fullRoute three fourSmall four fiveSmall five (atSeventeen five last) six

end EFL13M33Three.QuadNine.OddThree.LongRows
