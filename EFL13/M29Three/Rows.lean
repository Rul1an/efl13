module
public import EFL13.M29Three.Check
public import EFL13.M29Three.Normal
public import EFL13.M31One.Check
public import EFL13.M36Census.Batch
@[expose] public section
namespace EFLM29Three.Rows
open Finset EFL13Geometry EFL13Completion EFLThreeFivesM25 EFL13M32Pairs EFLM31One EFLM36Census EFLM34Overlap EFLMixedPairs EFLM29Three.Check
theorem plain (es : List Edge) (ok : peelOK (fun x => (12-deg (family es) x)/2) ∅ es = true) :
    GraphOK (family es) := by
  intro Q g cap two few eq
  apply EFLM30Two.bulk_plan g few _ eq
  · simpa only [eq] using ok
  · have h : Q.filter (4 ≤ ·.card) = Q.filter (·.card=4) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun ⟨l,h⟩ => ⟨l,le_antisymm (cap _ l) h⟩,fun ⟨l,h⟩ => ⟨l,h.ge⟩⟩
    rw [h];change count Q 4 ≤ 3;omega

structure Rep where
  edges : List Edge
  graph : PairGraph (family edges)
  admissible : GraphOK (family edges)
def simple (es : List Edge) (ne : es.all (fun e => e.1 != e.2) = true)
    (ok : peelOK (fun x => (12-deg (family es) x)/2) ∅ es = true) : Rep :=
  ⟨es,pair_graph _ ne,plain es ok⟩
structure Witness where
  rep : Rep
  order : List (Fin 13)
def Witness.mat (w : Witness) := matrix (adjacent (family w.rep.edges)) w.order
def Witness.valid (w : Witness) := decide (w.order.Nodup ∧ w.order.toFinset = univ)
def Good (m : Matrix) := ∃ w : Witness, w.valid = true ∧ w.mat = m
def Root (ds : List Nat) := ∀ m ∈ walk 13 ds ds, Good m
theorem fromTable (ds : List Nat) (ws : List Witness) (valid : ws.all Witness.valid = true)
    (eq : (walk 13 ds ds) = ws.map Witness.mat) : Root ds := by
  intro m hm
  obtain ⟨w,hw,eq'⟩ := List.mem_map.mp (eq ▸ hm)
  exact ⟨w,List.all_eq_true.mp valid _ hw,eq'⟩
theorem profile (all : ∀ ds ∈ EFLM29Three.Normal.degreeRoots 9, Root ds) (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (q3 : count Q 4 = 3) (p9 : count Q 2 = 9)
    (few : count Q 3 ≤ 20) : Colorable Q := by
  let G := pairs Q
  have gp : PairGraph G := fun _ h => (mem_filter.mp h).2
  obtain ⟨U,V,W,uv,uw,vw,eq⟩ := card_eq_three.mp q3
  have odds := EFLM29Three.odd_count g cap uv uw vw eq
  have bound (x : Fin 13) : deg G x ≤ 12 := by
    have d := local_budget g x
    change deg G x + _ ≤ 12 at d
    omega
  obtain ⟨xs,nd,full,root,hit⟩ := EFLM29Three.Normal.normalized gp 9 p9 bound odds
  obtain ⟨w,ok,rep⟩ := all _ root _ hit
  obtain ⟨ny,cover⟩ := of_decide_eq_true ok
  obtain ⟨p,iso⟩ := matrix_iso gp w.rep.graph xs w.order nd ny full cover rep
  apply EFL13RankSixCatalogue.colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  have cnt (k : Nat) : count (EFL13RankSixCatalogue.permFamily p Q) k = count Q k := by
    unfold count;rw [perm_filter p Q (·=k),EFL13R6Inv.card_perm]
  apply w.rep.admissible _ ⟨gg.size,gg.linear,gg.complete⟩ _ ((cnt _).trans q3) ((cnt _).le.trans few) ((perm_filter p Q (·=2)).trans iso)
  intro L l;obtain ⟨M,m,rfl⟩ := mem_image.mp l;rw [card_map];exact cap M m
end EFLM29Three.Rows
