module
public import EFL13.M33Three.LeafPentTwin
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

def joinedFour (Q : Family) :=
  (∀ p, degree Q p ≤ 4) ∧ ∃ x y, OrderedHubs Q x y ∧ degree Q x = 4 ∧ degree Q y = 4 ∧
    ((tri Q) \ (atPt (tri Q) x ∪ atPt (tri Q) y)).card = 4

def pairsLeft (Q : Family) :=
  joinedFour Q ∨ (balanced Q ∧ ∃ x y, second Q x y)

theorem cutEleven (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (no : ¬ Colorable Q) : pairsLeft Q := by
  obtain ⟨_,a,b,hub,ls,top,best,n⟩ := Table.remainder lin sz cap t.ge (by omega) no
  simp [Table.lastHubs,t] at ls
  rcases ls with ⟨u,v⟩|⟨u,v⟩
  · have g : narrow Q a := by
      intro U r p m ne
      by_contra! h
      obtain ⟨q,j⟩ := mem_filter.mp r
      have hub' : OrderedHubs Q a p := ⟨ne.symm,⟨U,q,j,m⟩,by omega,top p⟩
      have := best a p hub' rfl
      omega
    obtain ⟨bal,y,k⟩ := twoOrDone lin sz cap t u g (fun p => (top p).trans u.le) no
    exact .inr ⟨bal,a,y,k⟩
  refine .inl ⟨fun p => (top p).trans u.le,a,b,hub,u,v,?_⟩
  change ((tri Q) \ (atPt (tri Q) a ∪ atPt (tri Q) b)).card + degree Q a + degree Q b =
    count Q 3 + 1 at n
  omega

theorem atMostOne (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (few : (univ.filter fun p => 4 ≤ degree Q p).card ≤ 1) :
    Colorable Q := by
  have eq (a b) (x : 4 ≤ degree Q a) (y : 4 ≤ degree Q b) : a = b :=
    card_le_one.mp few a (mem_filter.mpr ⟨mem_univ _,x⟩) b (mem_filter.mpr ⟨mem_univ _,y⟩)
  by_contra no
  rcases cutEleven lin sz cap t no with ⟨_,a,b,h,u,v,_⟩|⟨_,a,b,ne,u,v,_⟩
  · exact h.1 (eq a b u.ge v.ge)
  exact ne (eq a b (by omega) (by omega))

theorem reduceEleven (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11)
    (a : joinedFour Q → Colorable Q)
    (b : balanced Q → ∀ x y, second Q x y → Colorable Q) : Colorable Q := by
  by_contra no
  rcases cutEleven lin sz cap t no with h|⟨h,x,y,u⟩
  · exact no (a h)
  exact no (b h x y u)

end Pent
end EFL13M33Three.Outside.Regular.Leaf
