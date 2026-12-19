module
public import EFL13.M33Three.QuadNineWalk8
public import EFL13.M33Three.QuadNineEight
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Walk8
theorem pullVacant {Y : Line} {T : Family} {σ : Point ↪ Point} {c : Line → Shade}
    (vac : Vacant (Y.map σ) (send σ T) c p u) :
    Vacant Y T (fun e => c (e.map σ)) (fun x => p (σ x)) u := by
  constructor
  · intro x hx y hy eq
    exact σ.injective (vac.1 (mem_map_of_mem σ hx) (mem_map_of_mem σ hy) eq)
  · intro x hx ne e m h
    exact vac.2 _ (mem_map_of_mem σ hx) ne _ (inNet_send σ m) (mem_map_of_mem σ h)

def Bank8 (s : ℕ) (r0 : Rep) :=
  ∀ T, Stripe3.Listed T r0 → ∀ R : Fin 4 → Family,
    (∀ i, Row firstNine (R i)) → (∀ i, R i ⊆ net firstNine T) →
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    (∀ i, (R i).card ≤ 4) → Antitone (fun i => (R i).card) →
    (R 0).card + (R 1).card + (R 2).card + (R 3).card + s = 19 →
    ∃ (c : Line → Shade) (p : Lab), Works firstNine T c ∧
        (∀ i, Fits c 8 (R i)) ∧ Vacant firstNine T c p 8

theorem Quad.viaStage (S : Quad F L) {s : ℕ} {eps : Layer} (total : count F 3 = 19)
    (n : (outer F L).card = s) (small : s ≤ 8) (stage : Stage F L s eps)
    (banks : ∀ t ∈ eps, Bank8 s t) : Colorable F := by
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
  rw [S.tally,n] at total
  obtain ⟨c,p,w,k,v⟩ := banks t g _ ls R rows sub dis bd ord (by omega)
  rw [← y] at w v
  refine S.withEight (by omega) (pullWorks w) ?_ (pullVacant v)
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f
end EFL13M33Three.QuadNine
