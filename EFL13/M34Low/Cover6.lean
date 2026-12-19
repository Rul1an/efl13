module
public import EFL13.M32Low.Hub
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

def incidentOn {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  G.filter (x ∈ ·)

def allEdges6 : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 2

def rows : List (Finset (Finset (Fin 6)) × (Finset (Finset (Fin 6)) × Finset (Finset (Fin 6)))) :=
  [({{0,1},{2,3},{4,5}}, ({{0,2},{1,4},{3,5}}, {{0,5},{1,3},{2,4}})),
    ({{0,1},{2,4},{3,5}}, ({{0,2},{1,3},{4,5}}, {{0,5},{1,4},{2,3}})),
    ({{0,1},{2,5},{3,4}}, ({{0,2},{1,3},{4,5}}, {{0,4},{1,5},{2,3}})),
    ({{0,2},{1,3},{4,5}}, ({{0,1},{2,4},{3,5}}, {{0,5},{1,4},{2,3}})),
    ({{0,2},{1,4},{3,5}}, ({{0,1},{2,3},{4,5}}, {{0,5},{1,3},{2,4}})),
    ({{0,2},{1,5},{3,4}}, ({{0,1},{2,3},{4,5}}, {{0,4},{1,3},{2,5}})),
    ({{0,3},{1,2},{4,5}}, ({{0,1},{2,5},{3,4}}, {{0,5},{1,4},{2,3}})),
    ({{0,3},{1,4},{2,5}}, ({{0,1},{2,3},{4,5}}, {{0,5},{1,2},{3,4}})),
    ({{0,3},{1,5},{2,4}}, ({{0,1},{2,3},{4,5}}, {{0,4},{1,2},{3,5}})),
    ({{0,4},{1,2},{3,5}}, ({{0,1},{2,5},{3,4}}, {{0,5},{1,3},{2,4}})),
    ({{0,4},{1,3},{2,5}}, ({{0,1},{2,4},{3,5}}, {{0,5},{1,2},{3,4}})),
    ({{0,4},{1,5},{2,3}}, ({{0,1},{2,4},{3,5}}, {{0,3},{1,2},{4,5}})),
    ({{0,5},{1,2},{3,4}}, ({{0,1},{2,4},{3,5}}, {{0,4},{1,3},{2,5}})),
    ({{0,5},{1,3},{2,4}}, ({{0,1},{2,5},{3,4}}, {{0,4},{1,2},{3,5}})),
    ({{0,5},{1,4},{2,3}}, ({{0,1},{2,5},{3,4}}, {{0,3},{1,2},{4,5}}))]

def reserveCheck6 (G R S : Finset (Finset (Fin 6))) : Prop :=
  R ⊆ G ∧ S ⊆ G ∧ Disjoint R S ∧
  ∀ x : Fin 6, (incidentOn R x).card ≤ 1 ∧ (incidentOn S x).card ≤ 1 ∧
    (incidentOn (G \ (R ∪ S)) x).card ≤ 2

instance (G R S : Finset (Finset (Fin 6))) : Decidable (reserveCheck6 G R S) := by
  unfold reserveCheck6
  infer_instance

private def complete6 (m : Finset (Finset (Fin 6))) : Prop :=
  (∀ x : Fin 6, (incidentOn (allEdges6 \ m) x).card = 4) →
    ∃ row ∈ rows, row.1 = m ∧ reserveCheck6 (allEdges6 \ m) row.2.1 row.2.2

private instance (m : Finset (Finset (Fin 6))) : Decidable (complete6 m) := by
  unfold complete6
  infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem normalized_coverage :
    ∀ m : ↥(allEdges6.powersetCard 3), complete6 m.val := by
  decide +kernel

theorem normalized_reserve {G : Finset (Finset (Fin 6))} (sub : G ⊆ allEdges6)
    (card : G.card = 12) (degree : ∀ x, (incidentOn G x).card = 4) :
    ∃ R S, reserveCheck6 G R S := by
  let m := allEdges6 \ G
  have mc : m.card = 3 := by
    change (allEdges6 \ G).card = 3
    rw [card_sdiff_of_subset sub,card]
    decide
  have back : allEdges6 \ m = G := by
    ext L
    simp only [m,mem_sdiff]
    constructor
    · rintro ⟨hl,hn⟩
      by_contra ng
      exact hn ⟨hl,ng⟩
    · intro hl
      exact ⟨sub hl,fun h => h.2 hl⟩
  have mm : m ∈ allEdges6.powersetCard 3 := mem_powersetCard.mpr ⟨sdiff_subset,mc⟩
  have prop := normalized_coverage ⟨m,mm⟩
  unfold complete6 at prop
  rw [back] at prop
  obtain ⟨row,_,_,cert⟩ := prop degree
  exact ⟨row.2.1,row.2.2,cert⟩

end EFLM34Low
