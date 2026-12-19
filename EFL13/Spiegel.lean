module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

/-! Reflection replacement for finite families. An injective labelling into an
additive abelian group suffices; no universal existence of labels is assumed. -/
namespace EFLReflection
open Finset

variable {P G : Type*} [DecidableEq P] [AddCommGroup G]

def Reflects (label : P → G) (L : Finset P) (c : G) : Prop :=
  ∀ x ∈ L, ∃ y ∈ L, label y = c - label x

/-- Two distinct long lines may share a point, but it may not be a fixed point
of both assigned reflections. At a fixed point the centre is necessarily 2x. -/
def FixedOwners (F : Finset (Finset P)) (label : P → G) (center : Finset P → G) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, 3 ≤ A.card → 3 ≤ B.card →
    ∀ x ∈ A, x ∈ B → center A - label x = label x →
      center B - label x = label x → A = B

def color (label : P → G) (center : Finset P → G) (L : Finset P) : G :=
  if L.card = 2 then ∑ x ∈ L, label x else center L

def Proper {C : Type*} (F : Finset (Finset P)) (c : Finset P → C) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

private theorem pair_partner (label : P → G) {x : P} {L : Finset P}
    (pair : L.card = 2) (hx : x ∈ L) :
    ∃ y ∈ L, y ≠ x ∧ label y = (∑ z ∈ L, label z) - label x := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp pair
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨b,by simp,ab.symm, by simp [ab]⟩
  · have eq := mem_singleton.mp hx
    subst x
    exact ⟨a,by simp,ab, by simp [ab]⟩

theorem proper_of_reflections (F : Finset (Finset P)) (label : P → G)
    (inject : Function.Injective label) (center : Finset P → G)
    (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (closed : ∀ L ∈ F, 3 ≤ L.card → Reflects label L (center L))
    (owners : FixedOwners F label center) : Proper F (color label center) := by
  have partner {L : Finset P} (member : L ∈ F) {x : P} (hx : x ∈ L) :
      ∃ y ∈ L, label y = color label center L - label x ∧ (L.card = 2 → y ≠ x) := by
    by_cases pair : L.card = 2
    · obtain ⟨y,hy,ne,eq⟩ := pair_partner label pair hx
      exact ⟨y,hy,by simpa [color,pair] using eq,fun _ => ne⟩
    · obtain ⟨y,hy,eq⟩ := closed L member (by have := size L member; omega) x hx
      exact ⟨y,hy,by simpa [color,pair] using eq,fun bad => (pair bad).elim⟩
  intro A hA B hB different meet collision
  obtain ⟨x,hx⟩ := meet
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  obtain ⟨y,ya,ey,apartA⟩ := partner hA xa
  obtain ⟨z,zb,ez,apartB⟩ := partner hB xb
  have yz : y = z := inject (by rw [ey,ez,collision])
  subst z
  by_cases fixed : y=x
  · subst y
    have na : A.card ≠ 2 := fun h => apartA h rfl
    have nb : B.card ≠ 2 := fun h => apartB h rfl
    exact different (owners A hA B hB (by have := size A hA; omega)
      (by have := size B hB; omega) x xa xb
      (by simpa [color,na] using ey.symm) (by simpa [color,nb] using ez.symm))
  · have included : ({x,y} : Finset P) ⊆ A ∩ B := by
      exact insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr (mem_inter.mpr ⟨ya,zb⟩)⟩
    have two : ({x,y} : Finset P).card = 2 := by simp [Ne.symm fixed]
    have lower := card_le_card included
    have upper := linear A hA B hB different
    omega

/-- A finite group supplies precisely its cardinality as the available palette. -/
theorem finite_palette [Fintype G] (F : Finset (Finset P)) (label : P → G)
    (inject : Function.Injective label) (center : Finset P → G)
    (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (closed : ∀ L ∈ F, 3 ≤ L.card → Reflects label L (center L))
    (owners : FixedOwners F label center) :
    ∃ c : Finset P → Fin (Fintype.card G), Proper F c := by
  refine ⟨fun L => (Fintype.equivFin G) (color label center L), ?_⟩
  intro A hA B hB ne meet eq
  exact proper_of_reflections F label inject center size linear closed owners A hA B hB ne meet
    ((Fintype.equivFin G).injective eq)

end EFLReflection
