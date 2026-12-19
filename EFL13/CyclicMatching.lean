module
public import EFL13.SixReservePairs
@[expose] public section

namespace SixCyclic
open Finset Six
open SixCycle (relabel IsCycleType Vert Graph)

private def z7 : Graph := {{0,1},{2,3},{4,5}}
private def z34 : Graph := {{0,1},{3,4},{5,6}}

private theorem transport {X : Line} {S : Fam} (seven : X.card = 7)
    (support : ∀ L ∈ S, L ⊆ X) {G R : Graph} {f : Vert → P} (inj : Function.Injective f)
    (eq : S = relabel f G) (sub : R ⊆ G) (cardR : R.card = 3)
    (apart : ∀ L ∈ R, ∀ M ∈ R, ∀ x ∈ L, x ∈ M → L = M)
    (v : Vert) (old : ∀ x : Vert, (SixCycle.star G x).card = 2)
    (after : ∀ x : Vert, (SixCycle.star (G \ R) x).card = if x = v then 2 else 1) :
    ∃ Z ⊆ S, Apart Z ∧ Z.card = 3 ∧
      ∃ w ∈ X, (∀ x ∈ X, (star S x).card = 2) ∧
        ∀ x ∈ X, (star (S \ Z) x).card = if x = w then 2 else 1 := by
  let Z := relabel f R
  have injOn := inj.injOn (s := (univ : Finset Vert))
  have all_in (g : Graph) (L : Finset Vert) (_ : L ∈ g) : L ⊆ univ := subset_univ _
  have fX (x : Vert) : f x ∈ X := by
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (SixCycle.star G x).card by rw [old]; decide)
    obtain ⟨gL,xL⟩ := mem_filter.mp hL
    have mapped : L.image f ∈ S := eq.symm ▸ mem_image.mpr ⟨L,gL,rfl⟩
    exact support _ mapped (mem_image.mpr ⟨x,xL,rfl⟩)
  have subImage : univ.image f ⊆ X := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact fX i
  have sizeImage : (univ.image f).card = X.card := by
    rw [card_image_of_injective _ inj,seven,card_univ]
    decide
  have image : univ.image f = X := eq_of_subset_of_card_le subImage sizeImage.ge
  have zsub : Z ⊆ S := eq.symm ▸ image_mono (Finset.image f) sub
  have az : Apart Z := by
    intro L hL M hM x xL xM
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hL
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hM
    obtain ⟨p,hp,pEq⟩ := mem_image.mp xL
    obtain ⟨q,hq,qEq⟩ := mem_image.mp xM
    have pq := inj (pEq.trans qEq.symm)
    exact congrArg (Finset.image f) (apart E hE F hF p hp (pq.symm ▸ hq))
  have sz : Z.card = 3 := (SixCycle.card_relabel injOn (all_in R)).trans cardR
  have diff : S \ Z = relabel f (G \ R) := by
    rw [eq]
    exact (image_sdiff G R (image_injective inj)).symm
  have deg (g : Graph) (i : Vert) :
      (star (relabel f g) (f i)).card = (SixCycle.star g i).card := by
    change (SixCycle.star (relabel f g) (f i)).card = _
    rw [SixCycle.star_relabel injOn (all_in g) (mem_univ i),
      SixCycle.card_relabel injOn (all_in _)]
  refine ⟨Z,zsub,az,sz,f v,fX v,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (image.symm ▸ hx)
    rw [eq,deg]
    exact old i
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (image.symm ▸ hx)
    rw [diff,deg,after]
    simp [inj.eq_iff]

/-- A maximum three-edge reservation makes exactly one exterior point have
residual ordinary degree two. Each other exterior point has degree one. -/
theorem reserve_cycle {X : Line} {S : Fam} (seven : X.card = 7)
    (inside : ∀ L ∈ S, L ⊆ X) (cyclic : IsCycleType S) :
    ∃ Z ⊆ S, Apart Z ∧ Z.card = 3 ∧
      ∃ w ∈ X, (∀ x ∈ X, (star S x).card = 2) ∧
        ∀ x ∈ X, (star (S \ Z) x).card = if x = w then 2 else 1 := by
  obtain ⟨f,inj,eq | eq⟩ := cyclic
  · exact transport seven inside inj eq (R := z7) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) 6 (by decide +kernel) (by decide +kernel)
  · exact transport seven inside inj eq (R := z34) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)

end SixCyclic
