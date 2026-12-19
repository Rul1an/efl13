module
public import EFL13.M30Mixed.Placement
public import EFL13.M31One.Check
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFLM31One EFLM36Census
  EFLMixedPairs EFLRestColours EFL13RankSixCatalogue

attribute [local instance 2500] Finset.decidableDforallFinset

structure Order (atlas : Array (List Nat)) where
  id : Fin atlas.size
  xs : List (Fin 13)

def Order.graph {atlas} (o : Order atlas) := rawFamily atlas[o.id.val]
def Order.mat {atlas} (o : Order atlas) := matrix (adjacent o.graph) o.xs
def Order.ok {atlas} (o : Order atlas) :=
  decide (o.xs.Nodup ∧ o.xs.toFinset = univ) &&
    decide (∀ L ∈ o.graph, L.card = 2)

def Root (atlas : Array (List Nat)) (ds : List Nat) := ∀ m ∈ (walk 13 ds ds).filter (accepts ds),
  ∃ o : Order atlas, o.ok = true ∧ o.mat = m

theorem finite_root (atlas) (ds) (os : List (Order atlas)) (ok : os.all Order.ok = true)
    (eq : (walk 13 ds ds).filter (accepts ds) = os.map Order.mat) : Root atlas ds := by
  intro m inList
  obtain ⟨o,h,rfl⟩ := List.mem_map.mp (eq ▸ inList)
  exact ⟨o,List.all_eq_true.mp ok o h,rfl⟩

theorem profile {atlas : Array (List Nat)}
    (cover : ∀ ds ∈ EFLQuadHall.degreeRoots 11, Root atlas ds)
    (paint : ∀ es ∈ atlas.toList, GraphSol (rawFamily es))
    (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (q1 : count Q 4 = 1) (f1 : count Q 5 = 1) (p11 : count Q 2 = 11)
    (few : count Q 3 ≤ 18) : EFL13Completion.Colorable Q := by
  let G := pairs Q
  have gp : PairGraph G := fun _ h => (mem_filter.mp h).2
  obtain ⟨U,uu⟩ := card_eq_one.mp q1
  obtain ⟨uQ,uc⟩ := mem_filter.mp (uu ▸ mem_singleton_self U : U ∈ Q.filter (·.card=4))
  have oddQ : oddSites G = U := forced_quad g cap uu
  have bound (x : Fin 13) : deg G x ≤ 12 := by
    have d := local_budget g x
    change deg G x + _ ≤ 12 at d
    omega
  have ind (x y : Fin 13) (hx : odd (deg G x) = true) (hy : odd (deg G y) = true) :
      adjacent G x y = false := by
    apply decide_eq_false
    intro m
    have xy : ({x,y} : Line) ⊆ U := by
      rw [← oddQ]; intro z mem
      simp only [oddSites,mem_filter,mem_univ,true_and]
      rcases mem_insert.mp mem with rfl | m
      · simpa [odd] using hx
      · obtain rfl := mem_singleton.mp m; simpa [odd] using hy
    have two := gp _ m
    have neq : ({x,y} : Line) ≠ U := fun e => by rw [e,uc] at two; contradiction
    have inter := g.linear _ (mem_filter.mp m).1 U uQ neq
    rw [inter_eq_left.mpr xy,two] at inter
    omega
  obtain ⟨xs,nd,full,root,hit⟩ := EFLQuadHall.normalized gp 11 p11 bound (oddQ ▸ uc) ind
  obtain ⟨o,good,rep⟩ := cover _ root _ hit
  obtain ⟨vi,edges⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨ny,yy⟩ := (of_decide_eq_true vi : o.xs.Nodup ∧ o.xs.toFinset = univ)
  have gp' : ∀ L ∈ o.graph, L.card = 2 := of_decide_eq_true edges
  obtain ⟨p,iso⟩ := matrix_iso gp gp' xs o.xs nd ny full yy rep
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  have cnt (k : Nat) : count (permFamily p Q) k = count Q k := by
    unfold count; rw [perm_filter p Q (·=k),EFL13R6Inv.card_perm]
  apply paint _ (List.getElem_mem (l := atlas.toList) o.id.isLt) _ ⟨gg.size,gg.linear,gg.complete⟩ _
    ((cnt _).trans q1) ((cnt _).trans f1) ((cnt _).le.trans few) ((perm_filter p Q (·=2)).trans iso)
  intro L l; obtain ⟨M,m,rfl⟩ := mem_image.mp l; rw [card_map]; exact cap M m
end EFLM30Mixed
