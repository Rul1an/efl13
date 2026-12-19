module
public import EFL13.M33Three.QuadNineCells
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Cells
variable {Y Z A B C D E G : Line}
theorem rename (ya : A ⊆ Y) (yb : B ⊆ Y) (yc : C ⊆ Y)
    (zd : D ⊆ Z) (ze : E ⊆ Z) (zg : G ⊆ Z)
    (h : Y.card = Z.card) (ha : A.card = D.card) (hb : B.card = E.card)
    (hc : C.card = G.card) (ab : (A ∩ B).card = (D ∩ E).card)
    (ac : (A ∩ C).card = (D ∩ G).card) (bc : (B ∩ C).card = (E ∩ G).card)
    (abc : (A ∩ B ∩ C).card = (D ∩ E ∩ G).card) :
    ∃ σ : Point ↪ Point, Y.map σ = Z ∧ A.map σ = D ∧ B.map σ = E ∧ C.map σ = G := by
  classical
  let f := tag Y A B C
  let g := tag Z D E G
  let e (t : Tag) : {x // f x = t} ≃ {x // g x = t} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact sameCells ya yb yc zd ze zg h ha hb hc ab ac bc abc t)
  let σ := (Equiv.ofFiberEquiv e).toEmbedding
  have preserve (x : Point) : (σ x ∈ Z ↔ x ∈ Y) ∧ (σ x ∈ D ↔ x ∈ A) ∧
      (σ x ∈ E ↔ x ∈ B) ∧ (σ x ∈ G ↔ x ∈ C) := by
    have eq : g (σ x) = f x := Equiv.ofFiberEquiv_map e x
    simpa only [g,f,tag,Prod.mk.injEq,decide_eq_decide] using eq
  have move {U V : Line} (size : U.card = V.card) (inc : ∀ x, σ x ∈ V ↔ x ∈ U) :
      U.map σ = V := by
    apply eq_of_subset_of_card_le _ (by rw [card_map,size])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (inc x).mpr hx
  exact ⟨σ,move h (fun x => (preserve x).1),move ha (fun x => (preserve x).2.1),
    move hb (fun x => (preserve x).2.2.1),move hc (fun x => (preserve x).2.2.2)⟩
end Cells
end EFL13M33Three.QuadNine
