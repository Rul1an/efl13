module
public import EFL13.M33Three.QuadNineHidden
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
def blocks (F : Finset Line) (L : Line) (p : Lab) (b : Shade) :=
  L.filter (fun a => b ∈ (pairsAt F L a).image (middle p))

theorem Quad.band (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (b : Shade) (W : Line) (f : Point → Line) (inj : Set.InjOn f (↑W : Set Point))
    (good : ∀ x ∈ W, x ∈ hidden F L ∧ x ∈ f x ∧ f x ⊆ outside L ∧
      (f x).card = 2 ∧ middle p (f x) = b) :
    W.card ≤ (L \ blocks F L p b).card := by
  let B := blocks F L p b
  have pick (a : Point) (ha : a ∈ B) : ∃ e ∈ pairsAt F L a, middle p e = b :=
    mem_image.mp (mem_filter.mp ha).2
  choose! g hg mg using pick
  have sub : B ⊆ L := filter_subset _ _
  have gi : Set.InjOn g (↑B : Set Point) := by
    intro a ha d hd eq
    by_contra ne
    exact disjoint_left.mp (S.different (sub ha) (sub hd) ne) (hg a ha) (eq.symm ▸ hg d hd)
  have dis : Disjoint (W.image f) (B.image g) := by
    apply disjoint_left.mpr
    intro e h k
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,eq⟩ := mem_image.mp k
    exact hidden_off (a:=a) (good x hx).1
      (mem_biUnion.mpr ⟨g a,hg a ha,eq.symm ▸ (good x hx).2.1⟩)
  let A := W.image f ∪ B.image g
  have facts (e) (m : e ∈ A) : e ⊆ outside L ∧ e.card = 2 ∧ middle p e = b := by
    rcases mem_union.mp m with l|r
    · obtain ⟨x,h,rfl⟩ := mem_image.mp l
      exact (good x h).2.2
    · obtain ⟨a,h,rfl⟩ := mem_image.mp r
      exact ⟨(S.matching (sub h)).inside _ (hg a h),(S.matching (sub h)).size _ (hg a h),mg a h⟩
  have row : Row (outside L) A := by
    refine ⟨fun e h => (facts e h).1,fun e h => (facts e h).2.1,?_⟩
    intro e h d k ne
    obtain ⟨s,t,i⟩ := facts e h
    obtain ⟨v,w,j⟩ := facts d k
    exact disjoint_left.mpr fun _ m n => ne (mid_separate lab s v t w m n (i.trans j.symm))
  have small : support A ⊆ outside L := by
    intro x h
    obtain ⟨e,m,q⟩ := mem_biUnion.mp h
    exact row.inside e m q
  have le := card_le_card small
  rw [row.card,S.nine] at le
  unfold A at le
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_image_of_injOn gi] at le
  change W.card ≤ (L \ B).card
  rw [card_sdiff_of_subset sub,S.four]
  omega

theorem Quad.assign (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (W : Line) (f : Point → Line) (inj : Set.InjOn f (↑W : Set Point))
    (good : ∀ x ∈ W, x ∈ hidden F L ∧ x ∈ f x ∧ f x ⊆ outside L ∧ (f x).card = 2) :
    ∃ a : Point → Point, (∀ x ∈ W, a x ∈ L \ blocks F L p (middle p (f x))) ∧
      ∀ x ∈ W, ∀ y ∈ W, a x = a y → middle p (f x) = middle p (f y) → x = y := by
  classical
  let U (b : Shade) := W.filter (fun x => middle p (f x) = b)
  let V (b : Shade) := L \ blocks F L p b
  have size (b : Shade) : (U b).card ≤ (V b).card := by
    apply S.band lab b _ f (inj.mono (show (↑(U b) : Set Point) ⊆ ↑W from fun _ m => (mem_filter.mp m).1))
    intro x h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨h1,h2,h3,h4⟩ := good x m
    exact ⟨h1,h2,h3,h4,e⟩
  have emb (b : Shade) : Nonempty (↥(U b) ↪ ↥(V b)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_coe];exact size b)
  let g (b : Shade) := Classical.choice (emb b)
  let a (b : Shade) (x : Point) := if h : x ∈ U b then (g b ⟨x,h⟩).val else 0
  refine ⟨fun x => a (middle p (f x)) x,?_,?_⟩
  · intro x h
    have m : x ∈ U (middle p (f x)) := mem_filter.mpr ⟨h,rfl⟩
    simp only [a,dite_eq_left m]
    exact (g _ ⟨x,m⟩).property
  · intro x hx y hy same eq
    change a (middle p (f x)) x = a (middle p (f y)) y at same
    rw [eq] at same
    have m : x ∈ U (middle p (f y)) := mem_filter.mpr ⟨hx,eq⟩
    have n : y ∈ U (middle p (f y)) := mem_filter.mpr ⟨hy,rfl⟩
    simp only [a,dite_eq_left m,dite_eq_left n] at same
    exact congrArg Subtype.val ((g _).injective (Subtype.ext same))

end EFL13M33Three.QuadNine
