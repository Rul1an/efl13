module
public import EFL13.M34Low.Split
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

namespace EFLM34Low
open Finset

abbrev Graph4 := Graph 8
def high4 : Finset (Fin 8) := {0,1,2,3}
def low4 : Finset (Fin 8) := {4,5,6,7}
def lowTypes4 : List Graph4 := [∅,{{4,5}},{{4,5},{6,7}},{{4,5},{4,6}}]

def build4 (H L : Graph4) (A B C D : Finset (Fin 8)) : Graph4 :=
  H ∪ incidentPairs 4 A ∪ incidentPairs 5 B ∪ incidentPairs 6 C ∪ incidentPairs 7 D ∪ L

def degrees4 (G : Graph4) : Prop :=
  ∀ x : Fin 8, (incidentOn G x).card = if x.val < 4 then 4 else 2
instance (G : Graph4) : Decidable (degrees4 G) := by unfold degrees4; infer_instance

def valid4 (G R S : Graph4) (X : Finset (Fin 8)) : Prop :=
  R ⊆ G ∧ S ⊆ G ∧ Disjoint R S ∧
  (∀ x : Fin 8, (incidentOn R x).card ≤ 1 ∧ (incidentOn S x).card ≤ 1 ∧
    (incidentOn (G \ (inside G low4 ∪ (R ∪ S))) x).card ≤ 2) ∧
  ∀ L ∈ G \ (inside G low4 ∪ (R ∪ S)), (L ∩ X).card = 1

instance (G R S : Graph4) (X : Finset (Fin 8)) : Decidable (valid4 G R S X) := by
  unfold valid4
  infer_instance

abbrev Candidate4 := Graph4 × (Graph4 × Graph4 × Finset (Fin 8))
def hasCert4 (rs : List Candidate4) (G : Graph4) : Prop :=
  degrees4 G → ∃ r ∈ rs, r.1 = G ∧ valid4 G r.2.1 r.2.2.1 r.2.2.2

instance (rs : List Candidate4) (G : Graph4) : Decidable (hasCert4 rs G) := by
  unfold hasCert4
  infer_instance

end EFLM34Low
