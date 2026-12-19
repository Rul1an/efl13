module
public import EFL13.M31Five.Normalize
@[expose] public section
namespace EFLM31Five
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs EFLM36Census EFL13RankSixCatalogue EFLM31One
structure Model where
  graph : Family
  pairGraph : PairGraph graph
  works : modelWorks graph
structure Order where
  model : Model
  labels : List (Fin 13)
def Order.matrix (o : Order) := EFLM36Census.matrix (adjacent o.model.graph) o.labels
def Order.ok (o : Order) := decide (o.labels.Nodup ∧ o.labels.toFinset = univ)
def Covered (m : Matrix) := ∃ o : Order, o.ok = true ∧ o.matrix = m
def Root (ds : List Nat) := ∀ m ∈ walk 13 ds ds, Covered m

theorem finite_root (ds : List Nat) (os : List Order) (ok : os.all Order.ok = true)
    (eq : walk 13 ds ds = os.map Order.matrix) : Root ds := by
  intro m mem
  rw [eq] at mem
  obtain ⟨o,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨o,List.all_eq_true.mp ok _ h,rfl⟩

theorem profile (all : ∀ ds ∈ roots 13 12 22, Root ds) (Q : Family) (g : EFLLeeg15.Lineair Q)
    {U : Line} (u : U ∈ Q) (five : U.card = 5) (short : ∀ M ∈ Q, M ≠ U → M.card ≤ 3)
    (few : count Q 3 ≤ 22) (p11 : count Q 2 = 11) : EFL13Completion.Colorable Q := by
  let G := pairs Q
  have gp : PairGraph G := fun _ h => (mem_filter.mp h).2
  have d (x : Fin 13) := degrees g u five short x
  obtain ⟨xs,nd,full,root,hit⟩ := normalized_even gp 11 p11
    (by intro x;have := d x;change deg G x + _ + _ = 12 at this;omega)
    (by intro x;have := d x;change deg G x + 2*_ + 4*_ = 12 at this;omega)
  obtain ⟨o,ok,rep⟩ := all _ root _ hit
  obtain ⟨ny,yy⟩ := (of_decide_eq_true ok : o.labels.Nodup ∧ o.labels.toFinset = univ)
  obtain ⟨p,iso⟩ := matrix_iso gp o.model.pairGraph xs o.labels nd ny full yy rep
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  apply o.model.works _ ⟨gg.size,gg.linear,gg.complete⟩ (U.map p.toEmbedding) (mem_image.mpr ⟨U,u,rfl⟩) (by simpa using five) _ _ _
  · intro M m ne
    obtain ⟨A,a,rfl⟩ := mem_image.mp m
    simpa using short A a (fun e => ne (congrArg (fun B : Line => B.map p.toEmbedding) e))
  · unfold count
    rw [perm_filter p Q (·=3),EFL13R6Inv.card_perm]
    exact few
  · exact (perm_filter p Q (·=2)).trans iso
end EFLM31Five
