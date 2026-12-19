module
public import EFL13.M33Three.ReciprocalTwoBatchLongFive
public import EFL13.M33Three.ReciprocalTwoBatchDirectRows
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
set_option autoImplicit false

def LongTables (layer : Layer) : Prop :=
  ∀ t ∈ layer, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
    EFL13Geometry.Linear T ∧ Table T

theorem generalLong {s t0 : ℕ} {layer : Layer}
    (few : s ≤ 5) (lo : 8 ≤ t0 - s) (hi : t0 - s ≤ 13)
    (last : s = 5 → t0 ≤ 16) (bank : LongTables layer)
    {F : Family} {L : Line} (S : Quad F L) (total : count F 3 = t0)
    (n : (outer F L).card = s) (stage : Stage F L s layer) : Colorable F := by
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

  have three : (send σ (outer F L)).card = s := by rw [send_size,n]
  have mm : mass R = t0 - s := by omega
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
  change (R 0).card + (R 1).card + (R 2).card + (R 3).card = t0 - s at mm
  have small : s ≤ 4 := by omega
  apply S.threeFull (by omega) P (R 3).card (by omega)
  intro i
  have eq : (P.R i).card = (R i).card := by unfold R; rw [send_size]
  rw [eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    split <;> omega


theorem atFourLong (bank : LongTables lev4) {t : ℕ} (a : 12 ≤ t) (b : t ≤ 17) :
    AtCross t 4 := by
  intro F L S total n _
  exact generalLong (by decide : 4 ≤ 5) (by omega) (by omega) (by omega) bank S total n (stage4 S)

theorem atFiveLong (bank : LongTables lev5) {t : ℕ} (a : 13 ≤ t) (b : t ≤ 16) :
    AtCross t 5 := by
  intro F L S total n _
  exact generalLong (by decide : 5 ≤ 5) (by omega) (by omega) (by omega) bank S total n (stage5 S)

end EFL13M33Three.QuadNine.OddThree.LongRows
