module
public import EFL13.M33Three.LeafMatchHall
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

theorem apartStars (sep : apart Q) (xy : x ≠ y) (dx : degree Q x = 4) (dy : degree Q y = 4) :
    Disjoint (atPt (tri Q) x) (atPt (tri Q) y) := by
  apply disjoint_left.mpr
  intro T a b
  have := sep T (mem_filter.mp a).1 x (mem_filter.mp a).2 dx y (mem_filter.mp b).2 xy.symm
  omega

theorem many (lin : Linear Q) (dy : degree Q y = 4)
    (dis : Disjoint (atPt (tri Q) x) (atPt (tri Q) y))
    (t : T ∈ atPt (tri Q) x) : 2 ≤ (options (atPt (tri Q) y) T).card := by
  obtain ⟨ht,xt⟩ := mem_filter.mp t
  have yt : y ∉ T := fun m => disjoint_left.mp dis t (mem_filter.mpr ⟨ht,m⟩)
  let B := atPt (tri Q) y
  let G := options B T
  have hit (D) (m : D ∈ B \ G) : ∃ p, p ∈ T.erase x ∧ p ∈ D := by
    obtain ⟨b,n⟩ := mem_sdiff.mp m
    have nd : ¬ Disjoint T D := fun h => n (mem_filter.mpr ⟨b,h⟩)
    obtain ⟨p,hp,q⟩ := not_disjoint_iff.mp nd
    have px : p ≠ x := by
      intro e
      exact disjoint_left.mp dis (mem_filter.mpr ⟨(mem_filter.mp b).1,e ▸ q⟩) b
    exact ⟨p,mem_erase.mpr ⟨px,hp⟩,q⟩
  choose! f a b using hit
  have inj : Set.InjOn f ↑(B \ G) := by
    intro D m U n e
    have d := mem_filter.mp (mem_sdiff.mp m).1
    have u := mem_filter.mp (mem_sdiff.mp n).1
    have ne : f D ≠ y := fun h => yt (h ▸ (mem_erase.mp (a D m)).2)
    exact Five.same lin (mem_filter.mp d.1).1 (mem_filter.mp u.1).1 ne (b D m) d.2
      (by rw [e]; exact b U n) u.2
  have bound := card_le_card_of_injOn f a inj
  have sub : G ⊆ B := filter_subset _ _
  have size : B.card = 4 := dy
  rw [card_sdiff_of_subset sub,size,card_erase_of_mem xt,(mem_filter.mp ht).2] at bound
  change 2 ≤ G.card
  omega

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
