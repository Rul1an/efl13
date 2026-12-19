module
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Basic
@[expose] public section

namespace EFLFan
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
abbrev Edges (V : Type) := Finset (Finset V)
def atPt (F : Edges V) (x : V) := F.filter (x ∈ ·)
def inside (F : Edges V) (S : Finset V) := F.filter (· ⊆ S)
def Pairs (F : Edges V) : Prop := ∀ L ∈ F, L.card = 2
def Valid (F : Edges V) (c : Finset V → C) := ∀ x, Set.InjOn c ↑(atPt F x)
def used (F : Edges V) (c : Finset V → C) (x : V) : Finset C := (atPt F x).image c
def duo (F : Edges V) (c : Finset V → C) (a b : C) := F.filter (fun L => c L = a ∨ c L = b)

variable {F : Edges V} {c : Finset V → C} {a b : C}
variable [Fintype V]

/-- A component containing x, specified only by closure and its edge lower bound. -/
theorem grow (sz : Pairs F) (x : V) : ∃ U : Finset V, x ∈ U ∧
    U.card ≤ (inside F U).card + 1 ∧ ∀ L ∈ F, ∀ y ∈ L, y ∈ U → L ⊆ U := by
  let G := univ.filter (fun U : Finset V => x ∈ U ∧ U.card ≤ (inside F U).card + 1)
  have ex : G.Nonempty := ⟨{x},mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  obtain ⟨U,hu,maxi⟩ := exists_max_image G card ex
  obtain ⟨hx,lim⟩ := (mem_filter.mp hu).2
  refine ⟨U,hx,lim,?_⟩
  intro L hL y hy yu
  by_contra nsub
  have large : U.card < (U ∪ L).card := card_lt_card
    ⟨subset_union_left,fun rev => nsub (subset_union_right.trans rev)⟩
  have small : (U ∪ L).card ≤ U.card + 1 := by
    have := card_union_add_card_inter U L
    have := sz L hL
    have : 0 < (U ∩ L).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨yu,hy⟩⟩
    omega
  have more : inside F U ⊂ inside F (U ∪ L) := by
    constructor
    · intro M hm
      obtain ⟨mf,ms⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mf,ms.trans subset_union_left⟩
    · intro rev
      exact nsub (mem_filter.mp (rev (mem_filter.mpr ⟨hL,subset_union_right⟩))).2
  have h := card_lt_card more
  exact large.not_ge (maxi _ (mem_filter.mpr ⟨mem_univ _,mem_union_left _ hx,by omega⟩))

omit [Fintype V] in
theorem degree_sum (sz : Pairs F) (U : Finset V) :
    ∑ y ∈ U, (atPt (inside F U) y).card = (inside F U).card * 2 := by
  simp only [atPt,card_filter]
  rw [sum_comm]
  have each (L) (hl : L ∈ inside F U) :
      ∑ y ∈ U, (if y ∈ L then 1 else 0 : ℕ) = 2 := by
    obtain ⟨mf,ms⟩ := mem_filter.mp hl
    have eq : U.filter (· ∈ L) = L := by
      ext z; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => ms h)
    rw [← card_filter,eq,sz _ mf]
  rw [sum_congr rfl each,sum_const,smul_eq_mul]

omit [Fintype V] in
theorem ends (sz : Pairs F) (ok : Valid F c) (a b : C) (U : Finset V)
    (bound : U.card ≤ (inside (duo F c a b) U).card + 1) :
    (U.filter (fun y => b ∉ used F c y)).card ≤ 2 := by
  let D := duo F c a b
  let B := inside D U
  have sub : B ⊆ F := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have point (y : V) (_hy : y ∈ U) :
      (atPt B y).card + (if b ∉ used F c y then 1 else 0) ≤ 2 := by
    have s : atPt B y ⊆ atPt F y := fun L h => by
      obtain ⟨hb,hy⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sub hb,hy⟩
    have inj : Set.InjOn c ↑(atPt B y) := fun _ h _ j => ok y (s h) (s j)
    have mem : ∀ z ∈ (atPt B y).image c, (z = a ∨ z = b) ∧ z ∈ used F c y := by
      intro z hz
      obtain ⟨L,hl,rfl⟩ := mem_image.mp hz
      exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hl).1).1).2,mem_image_of_mem c (s hl)⟩
    rw [← card_image_of_injOn inj]
    split
    · have r : (atPt B y).image c ⊆ {a} := by
        intro z hz; rw [mem_singleton]; have := mem z hz; grind
      have := card_le_card r
      rw [card_singleton] at this
      omega
    · have r : (atPt B y).image c ⊆ {a,b} := by
        intro z hz; simpa only [mem_insert,mem_singleton] using (mem z hz).1
      have h := (card_le_card r).trans (card_insert_le a {b})
      rw [card_singleton] at h
      omega
  have sums := sum_le_sum point
  have pair : Pairs D := fun L h => sz L (mem_filter.mp h).1
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at sums
  have eq : (∑ y ∈ U, (atPt B y).card) = B.card * 2 := degree_sum pair U
  change U.card ≤ B.card + 1 at bound
  omega

end EFLFan
