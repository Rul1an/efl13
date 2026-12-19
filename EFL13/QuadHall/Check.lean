module
public import EFL13.QuadHall.Normal
public import EFL13.QuadHall.Plan
public import EFL13.M31One.Check
@[expose] public section
namespace EFLQuadHall
open Finset EFL13Geometry EFLThreeFivesM25 EFL13RankSixCatalogue EFLM36Census EFLM34Overlap EFLMixedPairs EFLM31One
inductive Cert where
  | peel (p : QuadPlan)
  | hall (p : EFLQuadHall.Plan)
def Cert.edges : Cert → List Edge
  | .peel p => p.edges
  | .hall p => p.edges
def Cert.ok : Cert → Bool
  | .peel p => p.ok
  | .hall p => p.ok
def Cert.mat (p : Cert) := matrix (adjacent (family p.edges)) labels
def Cert.valid (p : Cert) := p.edges.all (fun e => e.1 != e.2) && p.ok
theorem Cert.sound {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (one : count Q 4 = 1) (few : count Q 3 ≤ 21) (p : Cert) (de : EFLMixedPairs.pairs Q = family p.edges)
    (ok : p.ok = true) : EFL13Completion.Colorable Q := by
  cases p with
  | peel v => exact v.sound g cap one (by omega) de ok
  | hall v =>
    obtain ⟨U,uu⟩ := card_eq_one.mp one
    exact v.sound g cap uu few de ok
def good (m : Matrix) := ∃ p : Cert, p.valid = true ∧ p.mat = m
def rootGood (ds : List Nat) := ∀ m ∈ (walk 13 ds ds).filter (accepts ds), good m
theorem of_list (ds : List Nat) (ps : List Cert) (ok : ps.all Cert.valid = true)
    (eq : (walk 13 ds ds).filter (accepts ds) = ps.map Cert.mat) : EFLQuadHall.rootGood ds := by
  intro m mem
  rw [eq] at mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,List.all_eq_true.mp ok _ h,rfl⟩
theorem profile (all : ∀ ds ∈ degreeRoots 12, EFLQuadHall.rootGood ds) (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (q1 : count Q 4 = 1) (p12 : count Q 2 = 12)
    (t21 : count Q 3 ≤ 21) : EFL13Completion.Colorable Q := by
  let G := EFLMixedPairs.pairs Q
  have gp : PairGraph G := fun _ h => (mem_filter.mp h).2
  obtain ⟨U,uu⟩ := card_eq_one.mp q1
  have u : U ∈ Q.filter (·.card = 4) := uu ▸ mem_singleton_self U
  obtain ⟨uQ,uc⟩ := mem_filter.mp u
  have oddQ : oddSites G = U := quad_is_odd g cap uu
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
  obtain ⟨xs,nd,full,root,hit⟩ := EFLQuadHall.normalized gp 12 p12 bound (oddQ ▸ uc) ind
  obtain ⟨plan,ok,rep⟩ := all _ root _ hit
  obtain ⟨pair_ok,plan_ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,iso⟩ := matrix_iso gp (pair_graph _ pair_ok) xs labels nd (by decide)
    full (by decide +kernel) rep
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  have cnt (k : Nat) : count (permFamily p Q) k = count Q k := by
    unfold count; rw [perm_filter p Q (· = k),EFL13R6Inv.card_perm]
  apply Cert.sound ⟨gg.size,gg.linear,gg.complete⟩ _ ((cnt 4).trans q1) ((cnt 3).le.trans t21) plan _ plan_ok
  · intro L l; obtain ⟨M,m,rfl⟩ := mem_image.mp l; rw [card_map]; exact cap M m
  · exact (perm_filter p Q (· = 2)).trans iso
end EFLQuadHall
