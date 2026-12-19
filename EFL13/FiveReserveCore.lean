module
public import EFL13.SixCapsBounds
public import EFL13.FisherColor
@[expose] public section

namespace SixCaps
open Finset Six

/-- A numbering of precisely the selected outside points. -/
structure Labeling (X : Line) (n : ℕ) where
  tag : P → Fin n
  point : Fin n → P
  inside : ∀ i, point i ∈ X
  left : ∀ x ∈ X, point (tag x) = x
  right : ∀ i, tag (point i) = i

noncomputable def Labeling.ofCard (X : Line) (n : ℕ) (size : X.card = n)
    (positive : 0 < n) : Labeling X n := by
  let e : ↥X ≃ Fin n := Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans size)
  let tag (x : P) : Fin n := if h : x ∈ X then e ⟨x,h⟩ else ⟨0,positive⟩
  let point (i : Fin n) : P := (e.symm i).val
  have inside (i) : point i ∈ X := (e.symm i).property
  refine ⟨tag,point,inside,?_,?_⟩
  · intro x hx
    simp [tag,point,hx]
  · intro i
    simp [tag,point,inside i]

theorem Labeling.injOn {X : Line} {n : ℕ} (e : Labeling X n) :
    Set.InjOn e.tag (X : Set P) := by
  intro x hx y hy same
  exact (e.left x hx).symm.trans ((congrArg e.point same).trans (e.left y hy))

namespace Five
abbrev Vert := Fin 5
abbrev Edge := Finset Vert
abbrev Graph := Finset Edge

def accepted : Finset Graph :=
  (((univ : Finset Vert).powersetCard 2).powersetCard 5).filter
    (fun G => ∀ x : Vert, (SixCycle.star G x).card = 2)

structure Row where
  lines : Graph
  take : Vert → Edge × Edge

def Row.Valid (r : Row) : Prop :=
  ∀ x, let (E,F) := r.take x
       E ∈ r.lines ∧ F ∈ r.lines ∧ Disjoint E F ∧ x ∉ E ∧ x ∉ F

instance (r : Row) : Decidable r.Valid := by
  unfold Row.Valid
  infer_instance

end Five
end SixCaps
