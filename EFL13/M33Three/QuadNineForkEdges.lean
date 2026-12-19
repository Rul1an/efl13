module
public import Mathlib.Algebra.Group.Fin.Basic
public import EFL13.M33Three.QuadNineForkArithmetic
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Edge := Finset Shade
abbrev Matching := Finset Edge
def ink (e : Edge) : Shade := ∑ x ∈ e, x
def inks (R : Matching) : Finset Shade := R.image ink

theorem pairInk {i j : Shade} (h : i ≠ j) : ink {i,j} = i+j := by
  simp [ink,h]

theorem other {x : Shade} {e : Edge} (two : e.card = 2) (m : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨i,j,h,rfl⟩ := card_eq_two.mp two
  rcases mem_insert.mp m with rfl|u
  · exact ⟨j,h,rfl⟩
  rw [mem_singleton.mp u]
  exact ⟨i,h.symm,pair_comm _ _⟩

theorem unique {x : Shade} {e f : Edge} (a : e.card = 2) (b : f.card = 2)
    (m : x ∈ e) (n : x ∈ f) (eq : ink e = ink f) : e = f := by
  obtain ⟨i,hi,rfl⟩ := other a m
  obtain ⟨j,hj,rfl⟩ := other b n
  rw [pairInk hi,pairInk hj] at eq
  rw [add_left_cancel eq]

theorem fiveImpossible (R : Matching) (size : R.card = 5)
    (two : ∀ e ∈ R, e.card = 2) (z : Shade) (one : ∀ e ∈ R, ink e = z) : False := by
  have dis : (↑R : Set Edge).PairwiseDisjoint id := by
    intro e he f hf ne
    exact disjoint_left.mpr fun _ x y => ne (unique (two e he) (two f hf) x y
      ((one e he).trans (one f hf).symm))
  have large : (R.biUnion id).card = 10 := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _e ∈ R, 2 := sum_congr rfl fun e m => two e m
      _ = 10 := by simp [size]
  have bd : (R.biUnion id).card ≤ 9 := (card_le_univ _).trans (by decide)
  omega

theorem fourBlocked (R : Fin 3 → Matching) (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (two : ∀ i, ∀ e ∈ R i, e.card = 2) (z : Shade) (nz : z ≠ 0)
    (all : ∀ i, z ∈ inks (R i)) (off : ∀ i, ∀ e ∈ R i, (0 : Shade) ∉ e)
    (d : Edge) (d2 : d.card = 2) (d0 : (0 : Shade) ∉ d) (miss : ∀ i, d ∉ R i)
    (eq : ink d = z) : False := by
  have get (i) : ∃ e ∈ R i, ink e = z := mem_image.mp (all i)
  choose e on color using get
  have inj : Function.Injective e := by
    intro i j h
    by_contra ne
    exact disjoint_left.mp (apart i j ne) (on i) (h.symm ▸ on j)
  let A := univ.image e
  have size : A.card = 3 := by unfold A;rw [card_image_of_injective _ inj];decide
  have zero : ∀ f ∈ A, (0 : Shade) ∉ f := by
    intro f m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact off i _ (on i)
  have no : d ∉ A := by
    intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact miss i (on i)
  have no0 : ({0,z} : Edge) ∉ insert d A := by
    intro h
    rcases mem_insert.mp h with h|m
    · exact d0 (h ▸ mem_insert_self _ _)
    · exact zero _ m (mem_insert_self _ _)
  apply fiveImpossible (insert {0,z} (insert d A)) _ _ z
  · intro f m
    rcases mem_insert.mp m with rfl|t
    · rw [pairInk nz.symm,zero_add]
    rcases mem_insert.mp t with rfl|n
    · exact eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp n
    exact color i
  · rw [card_insert_of_notMem no0,card_insert_of_notMem no,size]
  · intro f m
    rcases mem_insert.mp m with rfl|t
    · simp [nz.symm]
    rcases mem_insert.mp t with rfl|n
    · exact d2
    obtain ⟨i,_,rfl⟩ := mem_image.mp n
    exact two _ _ (on i)
end EFL13M33Three.QuadNine.Fork
