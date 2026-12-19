module
public import EFL13.M33Three.QuadNineShell8
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Walk8
theorem Quad.viaMass (S : Quad F L) {t : Rep} {σ : Point ↪ Point} {k : ℕ}
    (small : k ≤ 8) (massEq : (Anc F L).card + k = 19)
    (y : (outside L).map σ = firstNine)
    (ls : Stripe3.Listed (send σ (outer F L)) t) (bank : Bank8 k t) : Colorable F := by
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
  have bd (i : Fin 4) : (R i).card ≤ 4 := (size i).trans_le (S.row _ (P.anchor i).property).1
  have ord : Antitone (fun i => (R i).card) := by
    intro i j ij
    simp only [size]
    exact P.sorted ij
  have mass : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
    refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
      (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
    exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
  have cnt : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  rw [cnt] at mass
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at mass
  change (R 0).card + (R 1).card + (R 2).card + (R 3).card = _ at mass
  obtain ⟨c,p,w,k,v⟩ := bank _ ls R rows sub dis bd ord (by omega)
  rw [← y] at w v
  refine S.withEight (by omega) (pullWorks w) ?_ (pullVacant v)
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f
end EFL13M33Three.QuadNine
