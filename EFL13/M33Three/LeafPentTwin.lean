module
public import EFL13.M33Three.LeafPentLeaf
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

def second (Q : Family) (x y : P) :=
  x ≠ y ∧ degree Q x = 5 ∧ (degree Q y = 4 ∨ degree Q y = 5) ∧
  Disjoint (atPt (tri Q) x) (atPt (tri Q) y) ∧
  (∀ p, p ≠ x → p ≠ y → degree Q p ≤ 3) ∧
  ((remStar Q x) \ atPt (tri Q) y).card + degree Q y = 6

theorem twin (lin : Linear Q) (t : count Q 3 = 11) (dx : degree Q x = 5)
    (g : narrow Q x) (top : ∀ p, degree Q p ≤ 5) (ne : y ≠ x) (dy : 4 ≤ degree Q y) :
    second Q x y := by
  let R := remStar Q x
  have card : R.card = 6 := by
    change (tri Q).card = 11 at t
    change (atPt (tri Q) x).card = 5 at dx
    unfold R remStar
    rw [card_sdiff_of_subset (show atPt (tri Q) x ⊆ tri Q from filter_subset _ _),t,dx]
  have sub (p) (nx : p ≠ x) (dp : 4 ≤ degree Q p) : atPt (tri Q) p ⊆ R := by
    intro T u
    obtain ⟨m,h⟩ := mem_filter.mp u
    exact mem_sdiff.mpr ⟨m,fun v => (by have := g T v p h nx; omega)⟩
  have inside := sub y ne dy
  refine ⟨ne.symm,dx,by have := top y; omega,
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (inside b)).2 a),?_,?_⟩
  · intro p nx ny
    by_contra! h
    have meet : (atPt (tri Q) p ∩ atPt (tri Q) y).card ≤ 1 := by
      apply card_le_one.mpr
      intro U u V v
      obtain ⟨i,j⟩ := mem_inter.mp u
      obtain ⟨r,s⟩ := mem_inter.mp v
      exact Five.same lin (mem_filter.mp (mem_filter.mp i).1).1
        (mem_filter.mp (mem_filter.mp r).1).1 ny (mem_filter.mp i).2 (mem_filter.mp j).2
        (mem_filter.mp r).2 (mem_filter.mp s).2
    have le := card_le_card (union_subset (sub p nx h) inside)
    have sum := card_union_add_card_inter (atPt (tri Q) p) (atPt (tri Q) y)
    change 3 < (atPt (tri Q) p).card at h
    change 4 ≤ (atPt (tri Q) y).card at dy
    omega
  · change (R \ atPt (tri Q) y).card + (atPt (tri Q) y).card = 6
    rw [card_sdiff_of_subset inside,Nat.sub_add_cancel (card_le_card inside),card]

theorem twoOrDone (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (dx : degree Q x = 5) (g : narrow Q x)
    (top : ∀ p, degree Q p ≤ 5) (no : ¬ Colorable Q) :
    balanced Q ∧ ∃ y, second Q x y := by
  refine ⟨(balancedOrDone lin sz cap t dx g).resolve_right no,?_⟩
  by_contra! n
  apply no
  apply oneCentre lin sz cap t dx
  intro y ne
  exact le_of_not_gt (fun h => n y (twin lin t dx g top ne h))

end Pent
end EFL13M33Three.Outside.Regular.Leaf
