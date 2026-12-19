module
public import EFL13.M36Census.Degrees
public import Mathlib.Data.List.NodupEquivFin
@[expose] public section

namespace EFLM36Census
open Finset EFL13Geometry EFLThreeFivesM25 EFL13M32Pairs EFL13RankSixCatalogue

def colors (G : Family) : Prop := ∀ {Q : Family}, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 3) →
  (T Q).card ≤ 21 → P Q = G → EFL13Completion.Colorable Q

def covered (m : Matrix) : Prop := ∃ (H : Family) (ys : List Point), PairGraph H ∧ colors H ∧
  ys.Nodup ∧ ys.toFinset = univ ∧ matrix (adjacent H) ys = m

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

private theorem mapped_matrix (A : Point → Point → Bool) (p : Equiv.Perm Point) (xs : List Point) :
    matrix A (xs.map p) = matrix (fun x y => A (p x) (p y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [matrix,rowBits,List.map_map,Function.comp_def,ih]

private theorem align {xs ys : List Point} (nx : xs.Nodup) (ny : ys.Nodup)
    (xx : xs.toFinset = univ) (yy : ys.toFinset = univ) : ∃ p : Equiv.Perm Point, xs.map p = ys := by
  have allmem (zs : List Point) (full : zs.toFinset = univ) (z : Point) : z ∈ zs :=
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

private theorem perm_filter (p : Equiv.Perm Point) (Q : Family) (b : Nat → Prop) [DecidablePred b] :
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

theorem color_of_covered {G : Family} (gp : PairGraph G) (xs : List Point) (nd : xs.Nodup)
    (full : xs.toFinset = univ) (h : covered (matrix (adjacent G) xs)) : colors G := by
  obtain ⟨H,ys,hp,col,ny,yy,geometry⟩ := h
  obtain ⟨p,rel⟩ := align nd ny full yy
  rw [← rel,mapped_matrix] at geometry
  have sym (F : Family) (x y : Point) : adjacent F x y = adjacent F y x := by simp only [adjacent,pair_comm x y]
  have no (F : Family) (fp : PairGraph F) (z : Point) : adjacent F z z = false := by
    apply decide_eq_false; intro m; have a := fp _ m; simp at a
  have allmem (z : Point) : z ∈ xs := List.mem_toFinset.mp (full ▸ mem_univ z)
  have pair (x y : Point) : ({p x,p y} : Line) ∈ H ↔ ({x,y} : Line) ∈ G := by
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
  intro Q g rk few eq
  apply colorable_of_permFamily p
  have gg := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  apply col ⟨gg.size,gg.linear,gg.complete⟩
  · intro L l; obtain ⟨M,m,rfl⟩ := mem_image.mp l; rw [card_map]; exact rk M m
  · change ((permFamily p Q).filter (fun L => 3 ≤ L.card)).card ≤ 21
    rwa [perm_filter p Q (fun n => 3 ≤ n),EFL13R6Inv.card_perm]
  · exact (perm_filter p Q (· = 2)).trans ((congrArg (permFamily p) eq).trans iso)

end EFLM36Census
