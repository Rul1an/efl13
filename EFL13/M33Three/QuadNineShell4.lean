module
public import EFL13.M33Three.QuadNineMap4
public import EFL13.M33Three.QuadNineFour3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Wire4
def Bank4 (r0 : List ℕ) :=
  ∀ T, Stripe3.Listed T r0 → ∀ R : Fin 4 → Family,
    (∀ i, Row firstNine (R i)) → (∀ i, (R i).card = if i = 3 then 3 else 4) →
    (∀ i, R i ⊆ net firstNine T) → (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg T 0 →
    ∃ c : Line → Shade, Works firstNine T c ∧ ∀ i, Fits c 8 (R i)

theorem Quad.dims4 (S : Quad F L) (total : count F 3 = 19) (n : (outer F L).card = 4)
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

theorem Quad.byFour4 (S : Quad F L) (total : count F 3 = 19) (n : (outer F L).card = 4)
    (banks : ∀ t ∈ endpoints, Bank4 t) : Colorable F := by
  by_contra fail
  have hub := (S.lanes fail).resolve_left (fun weak => by have := weak.1; omega)
  obtain ⟨x,_,two,_,gap,_⟩ := hub
  obtain ⟨t,g,σ,y,z,ls⟩ := travel S n two ready
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sizes (i : Fin 4) : (R i).card = if i = 3 then 3 else 4 := by
    unfold R
    rw [send_size,S.dims4 total n P i]
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg (send σ (outer F L)) 0 := by
    rw [← z,deg_send]
    simp only [R,support_send]
    exact lt_of_le_of_lt (S.usedRows P x) gap
  obtain ⟨c,w,k⟩ := banks t g _ ls R rows sizes sub dis bound
  rw [← y] at w
  have large (a : Point) (ha : a ∈ L) : 3 ≤ r F L a := by
    have d := S.dims4 total n P (P.index a)
    rw [P.size S,P.back a ha] at d
    split at d <;> omega
  apply fail
  apply S.fromShelf large
  refine ⟨_,8,pullWorks w,?_⟩
  intro a ha
  have f := pullFits (k (P.index a))
  simpa only [Order4.R,P.back a ha] using f
end EFL13M33Three.QuadNine
