module
public import EFL13.M33Three.LeafDuoPaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

theorem finish (pair : Pairs R) (small : ∀ p, d R p ≤ 7)
    (star : ∀ p q, ({p,q} : Line) ∈ R → d R p = 7 → d R q = 7 → p = z ∨ q = z)
    (ok : Valid H c) :
    ∃ f : Line → Fin 13, Valid (H ∪ R) f ∧ ∀ T ∈ H, (f T).val = (c T).val := by
  obtain ⟨b,hb⟩ := forest (C:=Fin 7) R pair (fun p => by rw [Fintype.card_fin]; exact small p)
    (fun p => if p = z then 0 else 1) (fun _ => z) (by
      intro p q edge dp dq le
      rw [Fintype.card_fin] at dp dq
      rcases star p q edge dp dq with rfl|e
      · by_contra no
        simp [no] at le
      exact e)
  let a := fun T => (⟨(c T).val,by have := (c T).isLt; omega⟩ : Fin 13)
  let w := fun T => (⟨6+(b T).val,by have := (b T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T ∈ H then a T else w T,?_,fun T ht => by simp [ht,a]⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  have he := congrArg Fin.val eq
  dsimp only at he
  split at he <;> split at he <;> simp only [a,w] at he
  · rename_i h j
    exact ok p (mem_filter.mpr ⟨h,pt⟩) (mem_filter.mpr ⟨j,pu⟩) (Fin.ext he)
  · have := (c T).isLt; omega
  · have := (c U).isLt; omega
  rename_i h j
  exact hb p (mem_filter.mpr ⟨(mem_union.mp mt).resolve_left h,pt⟩)
    (mem_filter.mpr ⟨(mem_union.mp mu).resolve_left j,pu⟩) (Fin.ext (Nat.add_left_cancel he))


theorem decrease (lin : Linear Q) (sub : H ⊆ pairs Q) (p : P)
    (pos : 1 ≤ degree Q p) : d (pairs Q \ H) p + d H p ≤ 12 - 2 * degree Q p := by
  have bound : d (pairs Q) p ≤ 13 - (2 * degree Q p + 1) :=
    pairs_bound lin p (by omega)
  have cut : atPt (pairs Q \ H) p = atPt (pairs Q) p \ atPt H p := by
    ext T
    simp only [atPt,mem_filter,mem_sdiff]
    tauto
  have inc : atPt H p ⊆ atPt (pairs Q) p := filter_subset_filter _ sub
  have eq : d (pairs Q \ H) p + d H p = d (pairs Q) p := by
    unfold d
    rw [cut,card_sdiff_of_subset inc,Nat.sub_add_cancel (card_le_card inc)]
  omega

end Duo
end EFL13M33Three.Outside.Regular.Leaf
