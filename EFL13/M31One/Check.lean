module
public import EFL13.M31One.Normal
public import EFL13.M36Census.Batch
public import Mathlib.Data.List.NodupEquivFin
@[expose] public section

namespace EFLM31One
open Finset EFL13Geometry EFLThreeFivesM25 EFL13RankSixCatalogue EFLM36Census EFLM34Overlap EFLMixedPairs
private theorem eq_rows {α : Type*} (A B : α → α → Bool) (sa : ∀ x y, A x y = A y x)
    (sb : ∀ x y, B x y = B y x) (diag : ∀ x, A x x = B x x) (xs : List α)
    (same : matrix A xs = matrix B xs) : ∀ x ∈ xs, ∀ y ∈ xs, A x y = B x y := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨row,tail⟩ := List.cons.inj same
    have top (v) (m : v ∈ zs) : A z v = B z v := List.map_inj_left.mp row v m
    intro x h y k
    rcases List.mem_cons.mp h with e | hx
    · subst x
      rcases List.mem_cons.mp k with e | hy
      · subst y; exact diag _
      · exact top _ hy
    · rcases List.mem_cons.mp k with e | hy
      · subst y; rw [sa x z,sb x z]; exact top _ hx
      · exact ih tail _ hx _ hy

private theorem mapped_matrix (A : Fin 13 → Fin 13 → Bool) (p : Equiv.Perm (Fin 13)) (xs : List (Fin 13)) :
    matrix A (xs.map p) = matrix (fun x y => A (p x) (p y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [matrix,rowBits,List.map_map,Function.comp_def,ih]

private theorem align {xs ys : List (Fin 13)} (nx : xs.Nodup) (ny : ys.Nodup)
    (xx : xs.toFinset = univ) (yy : ys.toFinset = univ) : ∃ p : Equiv.Perm (Fin 13), xs.map p = ys := by
  have allmem (zs : List (Fin 13)) (full : zs.toFinset = univ) (z : Fin 13) : z ∈ zs :=
    List.mem_toFinset.mp (full ▸ mem_univ z)
  have size : xs.length = ys.length := by
    rw [← List.toFinset_card_of_nodup nx,← List.toFinset_card_of_nodup ny,xx,yy]
  let X := List.Nodup.getEquivOfForallMemList xs nx (allmem _ xx)
  let Y := List.Nodup.getEquivOfForallMemList ys ny (allmem _ yy)
  let p := X.symm.trans ((finCongr size).trans Y)
  refine ⟨p,List.ext_getElem (by simp [size]) ?_⟩
  intro i hi hj
  rw [List.getElem_map]
  change p (X ⟨i,by simpa using hi⟩) = _
  simp [p,Y]

theorem perm_filter (p : Equiv.Perm (Fin 13)) (Q : Family) (b : Nat → Prop) [DecidablePred b] :
    (permFamily p Q).filter (fun L => b L.card) = permFamily p (Q.filter (fun L => b L.card)) := by
  ext L
  constructor
  · intro l
    obtain ⟨l,h⟩ := mem_filter.mp l
    obtain ⟨M,m,rfl⟩ := mem_image.mp l
    exact mem_image.mpr ⟨M,mem_filter.mpr ⟨m,by simpa only [card_map] using h⟩,rfl⟩
  · intro l
    obtain ⟨M,m,rfl⟩ := mem_image.mp l
    obtain ⟨m,h⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,m,rfl⟩,by simpa only [card_map] using h⟩


theorem matrix_iso {G H : Family} (gp : PairGraph G) (hp : PairGraph H)
    (xs ys : List (Fin 13)) (nd : xs.Nodup) (ny : ys.Nodup) (full : xs.toFinset = univ)
    (yy : ys.toFinset = univ) (geometry : matrix (adjacent H) ys = matrix (adjacent G) xs) :
    ∃ p : Equiv.Perm (Fin 13), permFamily p G = H := by
  obtain ⟨p,rel⟩ := align nd ny full yy
  rw [← rel,mapped_matrix] at geometry
  have sym (F : Family) (x y : Fin 13) : adjacent F x y = adjacent F y x := by simp only [adjacent,pair_comm x y]
  have no (F : Family) (fp : PairGraph F) (z : Fin 13) : adjacent F z z = false := by
    apply decide_eq_false; intro m; have a := fp _ m; simp at a
  have allmem (z : Fin 13) : z ∈ xs := List.mem_toFinset.mp (full ▸ mem_univ z)
  have pair (x y : Fin 13) : ({p x,p y} : Line) ∈ H ↔ ({x,y} : Line) ∈ G := by
    have e := eq_rows _ _ (fun x y => sym H (p x) (p y)) (sym G)
      (fun z => (no H hp (p z)).trans (no G gp z).symm) _ geometry _ (allmem x) _ (allmem y)
    simpa only [adjacent,decide_eq_decide] using e
  have iso : permFamily p G = H := by
    ext L
    constructor
    · intro l
      obtain ⟨M,m,rfl⟩ := mem_image.mp l
      obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (gp M m)
      simpa using (pair x y).mpr m
    · intro l
      obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (hp L l)
      refine mem_image.mpr ⟨{p.symm x,p.symm y},(pair _ _).mp (by simpa using l),?_⟩
      simp
  exact ⟨p,iso⟩

def labels : List (Fin 13) := List.finRange 13

def QuadMat (q : QuadPlan) := matrix (adjacent (family q.edges)) labels
def QuadOK (q : QuadPlan) := q.edges.all (fun e => e.1 != e.2) && q.ok
def goodMatrix (m : Matrix) := ∃ p : QuadPlan, QuadOK p = true ∧ QuadMat p = m
def rootGood (ds : List Nat) := ∀ m ∈ (walk 13 ds ds).filter (accepts ds), goodMatrix m

theorem rootGood_of_list (ds : List Nat) (ps : List QuadPlan)
    (ok : ps.all QuadOK = true)
    (eq : (walk 13 ds ds).filter (accepts ds) = ps.map QuadMat) : rootGood ds := by
  intro m mem
  rw [eq] at mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,List.all_eq_true.mp ok _ h,rfl⟩

theorem profile (all : ∀ ds ∈ allowedRoots, rootGood ds) (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (q1 : count Q 4 = 1) (p9 : count Q 2 = 9)
    (t22 : count Q 3 ≤ 22) : EFL13Completion.Colorable Q := by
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
  obtain ⟨xs,nd,full,root,hit⟩ := normalized gp p9 bound (oddQ ▸ uc) ind
  obtain ⟨plan,ok,rep⟩ := all _ root _ hit
  obtain ⟨pair_ok,plan_ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,iso⟩ := matrix_iso gp (pair_graph _ pair_ok) xs labels nd (by decide)
    full (by decide +kernel) rep
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  have cnt (k : Nat) : count (permFamily p Q) k = count Q k := by
    unfold count; rw [perm_filter p Q (· = k),EFL13R6Inv.card_perm]
  apply plan.sound ⟨gg.size,gg.linear,gg.complete⟩ _ ((cnt 4).trans q1) ((cnt 3).le.trans t22) _ plan_ok
  · intro L l; obtain ⟨M,m,rfl⟩ := mem_image.mp l; rw [card_map]; exact cap M m
  · exact (perm_filter p Q (· = 2)).trans iso
end EFLM31One
