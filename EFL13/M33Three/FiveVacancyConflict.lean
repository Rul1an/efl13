module
public import EFL13.M33Three.FiveVacancyKit

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset EFLOuter8
variable {B : Blocks} {R : Fin 5 → Blocks}

def together (R : Fin 5 → Blocks) (x y : Block) : Prop := ∃ i, x ∈ R i ∧ y ∈ R i

theorem Legal.join (h : Legal B R) {x y z : Block} (xy : together R x y)
    (xz : together R x z) : together R y z := by
  obtain ⟨i,a,b⟩ := xy
  obtain ⟨j,c,d⟩ := xz
  cases h.unique i j x a c
  exact ⟨i,b,d⟩

theorem Legal.forbid (h : Legal B R) {x y z : Block} (ne : y ≠ z) (meet : ¬ Disjoint y z) :
    ¬ (together R x y ∧ together R x z) := by
  rintro ⟨a,b⟩
  obtain ⟨i,p,q⟩ := h.join a b
  exact meet (h.matching i y p z q ne)

def clash (B : Blocks) (f : Block → Shade) (x y : Block) : Prop :=
  x ∈ B ∧ y ∈ B ∧ x.card = 2 ∧ y.card = 2 ∧ x ≠ y ∧ Disjoint x y ∧ f x = f y

def Reject (P : Block → Block → Prop) : Prop :=
  ∀ x y z, y ≠ z → ¬ Disjoint y z → ¬ (P x y ∧ P x z)

def BlocksAll (B : Blocks) (P : Block → Block → Prop) : Prop :=
  ∀ u f, Bank B (fun _ => ∅) u f → ∃ x y, clash B f x y ∧ P x y

theorem Legal.blocked (h : Legal B R) (bad : ¬ ∃ u f, Bank B R u f) :
    BlocksAll B (together R) := by
  intro u f c
  by_contra no
  apply bad
  refine ⟨u,f,c.reserve,c.proper,?_,c.hits⟩
  intro i x a y b ne eq
  have p := h.eligible i x a
  have q := h.eligible i y b
  exact no ⟨x,y,⟨p.1,q.1,p.2,q.2,ne,h.matching i x a y b ne,eq⟩,i,a,b⟩

theorem viaConflicts (refute : ∀ P : Block → Block → Prop, (∀ ⦃x y⦄, P x y → P y x) →
    Reject P → BlocksAll B P → False) : CoversRows B := by
  intro R h
  by_contra bad
  apply refute (together R) _ _ (h.blocked bad)
  · rintro x y ⟨i,a,b⟩
    exact ⟨i,b,a⟩
  · intro x y z ne meet
    exact h.forbid ne meet

end EFL13M33Three.Vacancy
