module
public import EFL13.M33Three.LeafPentPlane
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pent
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp DoubleStar
variable {x y z p : P} {U V W T D F : Line} {B S : Family} {f : Line → Line}

def remStar (Q : Family) (x : P) := tri Q \ atPt (tri Q) x

theorem out (m : T ∈ remStar Q x) : T ∈ tri Q ∧ x ∉ T := by
  obtain ⟨t,n⟩ := mem_sdiff.mp m
  exact ⟨t,fun p => n (mem_filter.mpr ⟨t,p⟩)⟩

theorem hits (lin : Linear Q) (inc : S ⊆ atPt (tri Q) x)
    (u : U ∈ remStar Q x) (all : ∀ T ∈ S, ¬ Disjoint T U) :
    S.card ≤ 3 ∧ (3 ≤ S.card → U ⊆ S.biUnion id) := by
  have pick (T) (t : T ∈ S) : ∃ p, p ∈ T ∧ p ∈ U := not_disjoint_iff.mp (all _ t)
  choose! f a b using pick
  have inj : Set.InjOn f ↑S := by
    intro T t V v e
    have j := mem_filter.mp (inc t)
    have k := mem_filter.mp (inc v)
    have ne : f T ≠ x := fun h => (out u).2 (h ▸ b T t)
    exact Five.same lin (mem_filter.mp j.1).1 (mem_filter.mp k.1).1 ne (a T t) j.2
      (by rw [e]; exact a V v) k.2
  have sub : S.image f ⊆ U := image_subset_iff.mpr b
  have le := card_le_card sub
  rw [card_image_of_injOn inj,(mem_filter.mp (out u).1).2] at le
  refine ⟨le,fun big => ?_⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj,(mem_filter.mp (out u).1).2]; exact big)
  rw [← eq]
  intro p hp
  obtain ⟨T,t,rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨T,t,a T t⟩

theorem two (g : narrow Q x) (b : (remStar Q x).card = 6)
    (t : T ∈ atPt (tri Q) x) : 2 ≤ (options (remStar Q x) T).card := by
  obtain ⟨triT,xt⟩ := mem_filter.mp t
  obtain ⟨p,q,_,eq⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    rw [card_erase_of_mem xt,(mem_filter.mp triT).2])
  have few (i) (hi : i ∈ T.erase x) : ((atPt (tri Q) i).erase T).card ≤ 2 := by
    obtain ⟨ne,m⟩ := mem_erase.mp hi
    rw [card_erase_of_mem (show T ∈ atPt (tri Q) i from mem_filter.mpr ⟨triT,m⟩)]
    change degree Q i - 1 ≤ 2
    have := g T t i m ne
    omega
  let R := remStar Q x
  let M := options R T
  have sub : R \ M ⊆ (atPt (tri Q) p).erase T ∪ (atPt (tri Q) q).erase T := by
    intro V v
    obtain ⟨r,n⟩ := mem_sdiff.mp v
    obtain ⟨m,y⟩ := out r
    obtain ⟨i,a,c⟩ := not_disjoint_iff.mp (show ¬ Disjoint T V from fun d => n (mem_filter.mpr ⟨r,d⟩))
    have l : i ∈ T.erase x := mem_erase.mpr ⟨fun e => y (e ▸ c),a⟩
    have h : V ∈ (atPt (tri Q) i).erase T := mem_erase.mpr
      ⟨fun e => y (e.symm ▸ xt),mem_filter.mpr ⟨m,c⟩⟩
    simp only [eq,mem_insert,mem_singleton] at l
    rcases l with rfl|rfl
    · exact mem_union_left _ h
    exact mem_union_right _ h
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (few p (by simp [eq])) (few q (by simp [eq]))))
  rw [card_sdiff_of_subset (show M ⊆ R from filter_subset _ _)] at le
  change R.card = 6 at b
  change 2 ≤ M.card
  omega

end Pent
end EFL13M33Three.Outside.Regular.Leaf
