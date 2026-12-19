module
public import EFL13.M33Three.LeafFiveMarked
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p x : P} {F : P → Finset C} {B : PairMap}

theorem leftoverCount (x : P) :
    d (leftOver Q L B) x + d (marked Q L B) x = d (pairs Q) x := by
  have sub : atPt (marked Q L B) x ⊆ atPt (pairs Q) x := filter_subset_filter _ (filter_subset _ _)
  have eq : atPt (leftOver Q L B) x = atPt (pairs Q) x \ atPt (marked Q L B) x := by
    ext T
    simp only [atPt,leftOver,mem_filter,mem_sdiff]
    tauto
  unfold d
  rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

theorem activeLow (lin : Linear Q) (s : Internal p L (link Q) F B)
    (hx : x ∈ L) (ne : x ≠ p) (two : degree Q x = 2)
    (hi : 8 ≤ d (leftOver Q L B) x) : Isolated Q L x := by
  have bound : d (pairs Q) x ≤ 13 - (2 * degree Q x + 1) := pairs_bound lin x (by omega)
  have eq := leftoverCount (Q:=Q) (L:=L) (B:=B) x
  have gap (j) (hj : j ∈ L) (m : link Q x j) : B x j = none := by
    apply (kept (Q:=Q) (B:=B) hx hj ?_).2
    refine mem_sdiff.mpr ⟨m,fun h => ?_⟩
    have nonempty : 0 < d (marked Q L B) x := card_pos.mpr
      ⟨{x,j},mem_filter.mpr ⟨h,by simp⟩⟩
    omega
  intro j hj m
  have t := gap j hj m
  obtain ⟨k,hk,diff,n⟩ := s.extra x hx ne j hj m t
  exact diff (s.gaps x hx k hk j hj n m (gap k hk n) t)

theorem activeLeaf (lin : Linear Q) (s : Internal p L (link Q) F B)
    (hp : p ∈ L) (one : degree Q p = 1) (size : L.card = 5)
    (hi : 8 ≤ d (leftOver Q L B) p) : neighbours (leftOver Q L B) p ⊆ Lᶜ := by
  intro j h
  apply mem_compl.mpr
  intro hj
  obtain ⟨m,gap⟩ := kept hp hj (near.mp h)
  have ne : j ≠ p := by rintro rfl; exact loop _ m
  let D := (L.erase p).erase j
  have count : D.card = 3 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩),card_erase_of_mem hp,size]
  let f := fun y : P => ({p,y} : Line)
  have sub : D.image f ⊆ atPt (marked Q L B) p := by
    intro T ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    obtain ⟨kp,hk⟩ := mem_erase.mp hk
    have n := s.full j hj m gap k hk kp
    refine mem_filter.mpr ⟨?_,by simp [f]⟩
    by_contra miss
    have r : f k ∈ leftOver Q L B := mem_sdiff.mpr ⟨n,miss⟩
    exact kj (s.gaps p hp k hk j hj n m (kept hp hk r).2 gap)
  have inj : Set.InjOn f D := by
    intro i a k _ e
    have n := (mem_erase.mp (mem_erase.mp a).2).1
    have m : i ∈ f k := e ▸ (show i ∈ f i from by simp [f])
    simpa [f,n] using m
  have more := card_le_card sub
  rw [card_image_iff.mpr inj,count] at more
  change 3 ≤ d (marked Q L B) p at more
  have bound : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) := pairs_bound lin p (by omega)
  have := leftoverCount (Q:=Q) (L:=L) (B:=B) p
  omega
end Five
end EFL13M33Three.Outside.Regular.Leaf
