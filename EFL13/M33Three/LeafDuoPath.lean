module
public import EFL13.M33Three.LeafDuoGrow
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

variable {u v w r s : P}

def adj (i j p q : P) := (p = i ∧ q = j) ∨ (p = j ∧ q = i)

def path (x u w y v p q : P) :=
  adj x u p q ∨ adj u w p q ∨ adj w y p q ∨ adj y v p q

theorem pathFinish (pair : Pairs R) (small : ∀ p, d R p ≤ 7)
    (diff : x ≠ u ∧ x ≠ w ∧ x ≠ y ∧ x ≠ v ∧ u ≠ w ∧ u ≠ y ∧ u ≠ v ∧
      w ≠ y ∧ w ≠ v ∧ y ≠ v)
    (chain : ∀ p q, ({p,q} : Line) ∈ R → d R p = 7 → d R q = 7 → path x u w y v p q)
    (ok : Valid H c) :
    ∃ f : Line → Fin 13, Valid (H ∪ R) f ∧ ∀ T ∈ H, (f T).val = (c T).val := by
  obtain ⟨b,hb⟩ := forest (C:=Fin 7) R pair (fun p => by rw [Fintype.card_fin]; exact small p)
    (fun p => if p = w then 0 else if p = u ∨ p = y then 1 else 2)
    (fun p => if p = x then u else if p = v then y else w) (by
      intro p q edge dp dq le
      rw [Fintype.card_fin] at dp dq
      have m := chain p q edge dp dq
      unfold path adj at m
      grind only)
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



theorem conclude (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (h : Can (H ∪ tri Q)) (small : ∀ p, d (pairs Q \ H) p ≤ 7)
    (diff : x ≠ u ∧ x ≠ w ∧ x ≠ y ∧ x ≠ v ∧ u ≠ w ∧ u ≠ y ∧ u ≠ v ∧
      w ≠ y ∧ w ≠ v ∧ y ≠ v)
    (chain : ∀ p q, ({p,q} : Line) ∈ pairs Q \ H →
      d (pairs Q \ H) p = 7 → d (pairs Q \ H) q = 7 → path x u w y v p q) :
    Colorable Q := by
  have pair : Pairs (pairs Q \ H) := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  obtain ⟨c,ok⟩ := h
  obtain ⟨f,valid,_⟩ := pathFinish pair small diff chain ok
  have sub : Q ⊆ (H ∪ tri Q) ∪ (pairs Q \ H) := by
    intro U m
    by_cases pa : U.card = 2
    · by_cases insideU : U ∈ H
      · exact mem_union_left _ (mem_union_left _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,pa⟩,insideU⟩)
    have := sz U m
    have := cap U m
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,by omega⟩))
  refine ⟨fun U => f U.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ h
  exact ne (Subtype.ext (valid p (mem_filter.mpr ⟨sub X.property,hp⟩)
    (mem_filter.mpr ⟨sub Y.property,hq⟩) h))

end Duo
end EFL13M33Three.Outside.Regular.Leaf
