module
public import EFL13.Rainbow8.Assign
public import EFL13.Rainbow8.Split
@[expose] public section
namespace EFLRainbow8
open Finset
def vertices (e : Nat) : Finset (Fin 8) := univ.filter fun x => e.testBit x.val
def classEdges (f : Nat → Shade) (s : Shade) := edges.toFinset.filter fun m => f m = s
def missingAt (f : Nat → Shade) (s : Shade) := univ \ (classEdges f s).biUnion vertices
def blockedAnchors (k : Nat → Fin 6) (f : Nat → Shade) (s : Shade) :=
  univ.filter fun i : Fin 5 => digit i ∈ (classEdges f s).image k

private theorem twoEnds : ∀ m ∈ edges, (vertices m).card = 2 := by decide +kernel
private theorem shared : ∀ a ∈ edges, ∀ b ∈ edges,
    (∃ x, x ∈ vertices a ∧ x ∈ vertices b) → incident a b = true := by decide +kernel
theorem missing_count (f : Nat → Shade)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (s : Shade) : (missingAt f s).card + 2*(classEdges f s).card = 8 := by
  let C := classEdges f s
  have info {a} (h : a ∈ C) : a ∈ edges ∧ f a = s := by simpa [C,classEdges] using h
  have dis : (C : Set Nat).PairwiseDisjoint vertices := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro x xa xb
    exact proper a (info ha).1 b (info hb).1 ne (shared a (info ha).1 b (info hb).1 ⟨x,xa,xb⟩)
      ((info ha).2.trans (info hb).2.symm)
  have size : (C.biUnion vertices).card = 2*C.card := calc
    _ = ∑ m ∈ C, (vertices m).card := card_biUnion dis
    _ = ∑ _m ∈ C, 2 := sum_congr rfl fun m hm => twoEnds m (info hm).1
    _ = _ := by simp [Nat.mul_comm]
  have add := card_sdiff_add_card_eq_card (subset_univ (C.biUnion vertices))
  change (univ \ C.biUnion vertices).card + 2*C.card = 8
  simpa only [size,card_univ,Fintype.card_fin] using add

theorem blocked_le (k : Nat → Fin 6) (f : Nat → Shade) (s : Shade) :
    (blockedAnchors k f s).card ≤ (classEdges f s).card := by
  have inject : Function.Injective digit := by decide +kernel
  rw [← card_image_of_injective (blockedAnchors k f s) inject]
  refine (card_le_card ?_).trans (card_image_le (s:=classEdges f s) (f:=k))
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  exact (mem_filter.mp hv).2

theorem repair_points (k : Nat → Fin 6) (f : Nat → Shade)
    (proper : ∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → f a ≠ f b)
    (U : Finset (Fin 8)) (atMost : U.card ≤ 3) (miss : Fin 8 → Shade)
    (absent : ∀ x ∈ U, x ∈ missingAt f (miss x)) :
    ∃ choice : Fin 8 → Fin 5,
      (∀ x ∈ U, choice x ∉ blockedAnchors k f (miss x)) ∧
      ∀ x ∈ U, ∀ y ∈ U, miss x = miss y → choice x = choice y → x=y := by
  let free (s) := univ \ blockedAnchors k f s
  have room (s : Shade) : (U.filter (fun x => miss x = s)).card ≤ (free s).card := by
    have sb : U.filter (fun x => miss x = s) ⊆ missingAt f s := by
      intro x hx
      obtain ⟨inU,h⟩ := mem_filter.mp hx
      exact h ▸ absent x inU
    apply room_of_sizes ((card_le_card (filter_subset _ _)).trans atMost) (card_le_card sb)
      (missing_count f proper s) (blocked_le k f s)
    exact card_sdiff_add_card_eq_card (subset_univ (blockedAnchors k f s))
  obtain ⟨choice,can,inj⟩ := assign U miss free room
  exact ⟨choice,fun x hx => (mem_sdiff.mp (can x hx)).2,inj⟩
end EFLRainbow8
