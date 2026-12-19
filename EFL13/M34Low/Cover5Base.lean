module
public import EFL13.M34Low.Normalize
@[expose] public section

namespace EFLM34Low
open Finset

abbrev Graph5 := Finset (Finset (Fin 7))
def high5 : Finset (Fin 7) := {0,1,2,3,4}
def ll5 : Finset (Fin 7) := {5,6}
def star5 (x : Fin 7) (S : Finset (Fin 7)) : Graph5 := S.image (fun y => {x,y})

def build5 (H : Graph5) (A B : Finset (Fin 7)) (lo : Bool) : Graph5 :=
  H ∪ star5 5 A ∪ star5 6 B ∪ (if lo then {ll5} else ∅)

def degrees5 (G : Graph5) : Prop :=
  ∀ x : Fin 7, (incidentOn G x).card = if x.val < 5 then 4 else 2
instance (G : Graph5) : Decidable (degrees5 G) := by unfold degrees5; infer_instance

def relevant5 (G : Graph5) : Graph5 := if ll5 ∈ G then G.filter (· ⊆ high5) else G

def valid5 (G R S : Graph5) (X : Finset (Fin 7)) : Prop :=
  R ⊆ G ∧ S ⊆ G ∧ Disjoint R S ∧
  (∀ x : Fin 7, (incidentOn R x).card ≤ 1 ∧ (incidentOn S x).card ≤ 1 ∧
    (incidentOn (relevant5 G \ (R ∪ S)) x).card ≤ 2) ∧
  (ll5 ∉ G → ∀ L ∈ relevant5 G \ (R ∪ S), (L ∩ X).card = 1)
instance (G R S : Graph5) (X : Finset (Fin 7)) : Decidable (valid5 G R S X) := by
  unfold valid5
  infer_instance

abbrev Candidate5 := Graph5 × (Graph5 × Graph5 × Finset (Fin 7))
def hasCert5 (rs : List Candidate5) (G : Graph5) : Prop :=
  degrees5 G → ∃ r ∈ rs, r.1 = G ∧ valid5 G r.2.1 r.2.2.1 r.2.2.2
instance (rs : List Candidate5) (G : Graph5) : Decidable (hasCert5 rs G) := by
  unfold hasCert5
  infer_instance

end EFLM34Low
