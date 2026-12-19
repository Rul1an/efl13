module
public import EFL13.M33Three.AlmostCore
public import EFL13.M33Three.TenLinkedMaximum
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Regular Finset
variable {Q : Family}
abbrev starAt (Q : Family) (x : Fin 13) := (tri Q).filter (x ∈ ·)

theorem sparse_outside (lin : Linear Q) (p : Fin 13) (pos : 0 < degree Q p)
    (low : ∀ x ∈ support Q p, x ≠ p → degree Q x ≤ 2) :
    let U := (support Q p)ᶜ
    U.card + 2 * degree Q p = 12 ∧ 3 * count Q 3 ≤ 5 * degree Q p + ∑ x ∈ U, degree Q x := by
  have n := support_size lin p pos
  have bd := card_le_univ (support Q p)
  rw [Fintype.card_fin] at bd
  have pin : p ∈ support Q p := by
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (starAt Q p).card from pos)
    exact mem_biUnion.mpr ⟨T,ht,(mem_filter.mp ht).2⟩
  have small : ∑ x ∈ (support Q p).erase p, degree Q x ≤ 2 * (2 * degree Q p) := by
    calc
      _ ≤ ∑ _x ∈ (support Q p).erase p, 2 := sum_le_sum fun x h =>
        low x (mem_erase.mp h).2 (mem_erase.mp h).1
      _ = _ := by rw [sum_const,card_erase_of_mem pin,n,smul_eq_mul]; omega
  have total : ∑ x : Fin 13, degree Q x = 3 * count Q 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T) (h : T ∈ tri Q) : T.card = 3 := (mem_filter.mp h).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul]
    exact Nat.mul_comm _ _
  rw [← sum_add_sum_compl (support Q p), ← add_sum_erase _ _ pin] at total
  dsimp only
  constructor
  · rw [card_compl,Fintype.card_fin]; omega
  omega

theorem two_left (lin : Linear Q) {A : Family} (sub : A ⊆ tri Q) {x y : Fin 13} (ne : x ≠ y)
    (dx : Disjoint A (starAt Q x)) (dy : Disjoint A (starAt Q y)) :
    A.card + degree Q x + degree Q y ≤ count Q 3 + 1 := by
  have low : (starAt Q x ∩ starAt Q y).card ≤ 1 := by
    apply card_le_one.mpr
    intro L l M m
    by_contra diff
    have both (T) (h : T ∈ starAt Q x ∩ starAt Q y) : T ∈ Q ∧ ({x,y} : Line) ⊆ T := by
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact ⟨(mem_filter.mp (mem_filter.mp a).1).1,
        insert_subset (mem_filter.mp a).2 (singleton_subset_iff.mpr (mem_filter.mp b).2)⟩
    have le := (card_le_card (subset_inter (both L l).2 (both M m).2)).trans
      (lin _ (both L l).1 _ (both M m).1 diff)
    rw [card_pair ne] at le
    omega
  have u := card_union_add_card_inter (starAt Q x) (starAt Q y)
  have bound : (A ∪ (starAt Q x ∪ starAt Q y)).card ≤ count Q 3 :=
    card_le_card (union_subset sub (union_subset (filter_subset _ _) (filter_subset _ _)))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨dx,dy⟩)] at bound
  change A.card + (starAt Q x).card + (starAt Q y).card ≤ count Q 3 + 1
  omega

theorem outside_dis {p x : Fin 13} (out : x ∈ (support Q p)ᶜ) :
    Disjoint (starAt Q p) (starAt Q x) :=
  disjoint_left.mpr fun T a b => (mem_compl.mp out) (mem_biUnion.mpr ⟨T,a,(mem_filter.mp b).2⟩)

theorem largest_link (lin : Linear Q) (lo : 11 ≤ count Q 3) (top : ∀ x, degree Q x ≤ 5)
    {a b : Fin 13} (hub : OrderedHubs Q a b)
    (best : ∀ x y, OrderedHubs Q x y →
      degree Q x < degree Q a ∨ (degree Q x = degree Q a ∧ degree Q y ≤ degree Q b)) :
    ∀ x, degree Q x ≤ degree Q a := by
  have ha := hub.2.2.1
  have ord := hub.2.2.2
  have isolated (p : Fin 13) (hp : degree Q a < degree Q p)
      (x : Fin 13) (hx : x ∈ support Q p) (ne : x ≠ p) : degree Q x ≤ 2 := by
    obtain ⟨T,t,xt⟩ := mem_biUnion.mp hx
    obtain ⟨ht,pt⟩ := mem_filter.mp t
    by_contra! h
    rcases le_total (degree Q x) (degree Q p) with e|e
    · have := best p x ⟨ne.symm,⟨T,ht,pt,xt⟩,h,e⟩
      omega
    · have := best x p ⟨ne,⟨T,ht,xt,pt⟩,by omega,e⟩
      omega
  intro z
  by_contra! high
  have cap (p : Fin 13) : degree Q p ≤ 4 := by
    by_contra! h
    have := top p
    have more : degree Q a < degree Q p := by have := top z; omega
    obtain ⟨u,n⟩ := sparse_outside lin p (by omega) (isolated p more)
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show (support Q p)ᶜ.card = 2 by omega)
    rw [eq,sum_pair ne] at n
    have l := two_left lin (filter_subset (fun T => p ∈ T) (tri Q)) ne
      (outside_dis (by simp [eq])) (outside_dis (by simp [eq]))
    change degree Q p + degree Q x + degree Q y ≤ _ at l
    omega
  obtain ⟨u,n⟩ := sparse_outside lin z (by omega) (isolated z high)
  have dz : degree Q z = 4 := by have := cap z; omega
  let U := (support Q z)ᶜ
  change U.card + 2 * degree Q z = 12 at u
  change 3 * count Q 3 ≤ 5 * degree Q z + ∑ l ∈ U, degree Q l at n
  have size : U.card = 4 := by omega
  have ex : ∃ p ∈ U, degree Q p = 4 := by
    by_contra! h
    have le : ∑ x ∈ U, degree Q x ≤ ∑ _x ∈ U, 3 :=
      sum_le_sum fun x hx => by have := h x hx; have := cap x; omega
    rw [sum_const,size,smul_eq_mul] at le
    omega
  obtain ⟨p,hp,dp⟩ := ex
  obtain ⟨x,y,w,xy,xw,yw,e⟩ := card_eq_three.mp (show (U.erase p).card = 3 by
    rw [card_erase_of_mem hp,size])
  rw [← add_sum_erase _ _ hp,e,sum_insert (by simp [xy,xw]),sum_pair yw] at n
  let A := starAt Q z ∪ starAt Q p
  have hA : A.card = 8 := by
    rw [show A = _ from rfl,card_union_of_disjoint (outside_dis hp)]
    exact (congrArg₂ Nat.add dz dp)
  have clear (v : Fin 13) (hv : v ∈ U.erase p) (dv : 2 < degree Q v) :
      Disjoint A (starAt Q v) := by
    apply disjoint_union_left.mpr
    refine ⟨outside_dis (mem_erase.mp hv).2,disjoint_left.mpr ?_⟩
    intro T ht h
    exact (not_le_of_gt dv) (isolated p (by omega) v
      (mem_biUnion.mpr ⟨T,ht,(mem_filter.mp h).2⟩) (mem_erase.mp hv).1)
  have cut (i j : Fin 13) (ij : i ≠ j) (hi : i ∈ U.erase p) (hj : j ∈ U.erase p)
      (di : 2 < degree Q i) (dj : 2 < degree Q j) :
      8 + degree Q i + degree Q j ≤ count Q 3 + 1 := by
    rw [← hA]
    exact two_left lin (union_subset (filter_subset _ _) (filter_subset _ _)) ij
      (clear i hi di) (clear j hj dj)
  have xx : x ∈ U.erase p := by simp [e]
  have yy : y ∈ U.erase p := by simp [e]
  have ww : w ∈ U.erase p := by simp [e]
  have ax := cap x
  have ay := cap y
  have aw := cap w
  have bx := cut x y xy xx yy
  have by' := cut x w xw xx ww
  have bw := cut y w yw yy ww
  omega
end EFL13M33Three.Outside
