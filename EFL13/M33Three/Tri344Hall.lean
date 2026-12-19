module
public import EFL13.M33Three.TripleHall
public import EFL13.M33Three.Tri345Pairs
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
abbrev Paint := Fin 4 → Fin 13

structure Row (A : Line) (f : Paint) : Prop where
  inj : Function.Injective f
  inside : ∀ i, f i ∈ A

def ban (f g : Paint) (y w : Fin 13) (i : Fin 4) : Line :=
  insert (f i) (insert (g i) (if i = 0 then {y} else if i = 1 then {w} else ∅))

variable {f g : Paint} {x y z w p : Fin 13} {s : Finset (Fin 4)}

theorem smallBan (f g : Paint) (y w : Fin 13) (i : Fin 4) :
    (ban f g y w i).card ≤ 3 := by
  unfold ban
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans ?_) 1)
  split_ifs <;> simp

theorem hitsTwo (hf : Function.Injective f) (hg : Function.Injective g)
    (all : ∀ i ∈ s, p ∈ ban f g y w i)
    (ny : p ≠ y ∨ 0 ∉ s) (nw : p ≠ w ∨ 1 ∉ s) : s.card ≤ 2 := by
  let L := s.filter (fun i => f i = p)
  let R := s.filter (fun i => g i = p)
  have l : L.card ≤ 1 := card_le_one.mpr (fun _ a _ b =>
    hf ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm))
  have r : R.card ≤ 1 := card_le_one.mpr (fun _ a _ b =>
    hg ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm))
  have sub : s ⊆ L ∪ R := by
    intro i hi
    have := all i hi
    simp only [L,R,mem_union,mem_filter,hi,true_and]
    simp only [ban,mem_insert] at this
    split_ifs at this <;> simp only [mem_singleton,notMem_empty] at this <;> grind
  exact (card_le_card sub).trans ((card_union_le L R).trans (Nat.add_le_add l r))

theorem common3 (hf : Function.Injective f) (hg : Function.Injective g)
    (yw : y ≠ w) (fw : f 0 ≠ w) (gw : g 0 ≠ w)
    (big : 3 ≤ s.card) (all : ∀ i ∈ s, p ∈ ban f g y w i) :
    (0 ∈ s ∧ p = y) ∨ (0 ∉ s ∧ p = w) := by
  by_cases zero : 0 ∈ s
  · have nw : p ≠ w := by
      intro e
      have := all 0 zero
      simp only [e,ban,ite_true,mem_insert,mem_singleton] at this
      grind
    refine Or.inl ⟨zero,?_⟩
    by_contra ny
    have := hitsTwo hf hg all (.inl ny) (.inl nw)
    omega
  refine Or.inr ⟨zero,?_⟩
  by_contra nw
  have := hitsTwo hf hg all (.inr zero) (.inl nw)
  omega

theorem common2 (yw : y ≠ w) (fw : f 0 ≠ w) (gw : g 0 ≠ w)
    (big : 2 ≤ s.card) :
    ∃ B : Line, B.card ≤ 2 ∧ ∀ p, (∀ i ∈ s, p ∈ ban f g y w i) → p ∈ B := by
  by_cases low : ∃ i ∈ s, i ≠ 0 ∧ i ≠ 1
  · obtain ⟨i,hi,n,m⟩ := low
    refine ⟨{f i,g i},(card_insert_le _ _).trans (by simp),?_⟩
    intro p h
    simpa [ban,n,m] using h i hi
  have sub : s ⊆ {0,1} := by
    intro i hi
    simp only [mem_insert,mem_singleton]
    by_contra! h
    exact low ⟨i,hi,h⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair (by decide : (0 : Fin 4) ≠ 1)];exact big)
  refine ⟨{f 1,g 1},(card_insert_le _ _).trans (by simp),?_⟩
  intro p h
  have zero := h 0 (by simp [eq])
  have one := h 1 (by simp [eq])
  simp only [ban,show (1 : Fin 4) ≠ 0 by decide,ite_false,ite_true,
    mem_insert,mem_singleton] at zero one ⊢
  grind
end EFL13M33Three.Tri344
