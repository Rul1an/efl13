module
public import EFL13.M33Three.LeafSharpSwap
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {X Y : Line} {x z : P}

theorem merge (b : Line → Fin 7) (hb : Valid H b) (c : Line → Fin 6)
    (hc : Valid S c) : Colorable (H ∪ S) := by
  let v (T : Line) := if T ∈ S then (⟨(c T).val+7,by have := (c T).isLt; omega⟩ : Fin 13)
    else (⟨(b T).val,by have := (b T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => v T.val,?_⟩
  rintro A B ne ⟨p,pa,pb⟩ eq
  apply ne
  apply Subtype.ext
  have e := congrArg Fin.val eq
  dsimp only [v] at e
  split at e <;> split at e <;> simp only at e
  · rename_i h j
    exact hc p (mem_filter.mpr ⟨h,pa⟩) (mem_filter.mpr ⟨j,pb⟩)
      (Fin.ext (Nat.add_right_cancel e))
  · have := (b B.val).isLt; omega
  · have := (b A.val).isLt; omega
  rename_i h j
  exact hb p (mem_filter.mpr ⟨(mem_union.mp A.property).resolve_right h,pa⟩)
    (mem_filter.mpr ⟨(mem_union.mp B.property).resolve_right j,pb⟩) (Fin.ext e)

theorem augment {α : Type} (b : Line → α) (hb : Valid H b) (k : α)
    (fresh : ∀ i ∈ U, ∀ T ∈ atPt H i, b T ≠ k) :
    ∃ c : Line → α, Valid (insert U H) c := by
  classical
  let c (T : Line) := if T = U then k else b T
  have old (T) (m : T ≠ U) : c T = b T := ite_eq_right m
  have new : c U = k := ite_eq_left rfl
  refine ⟨c,?_⟩
  intro i T ht V hv e
  obtain ⟨a,h⟩ := mem_filter.mp ht
  obtain ⟨j,g⟩ := mem_filter.mp hv
  by_cases t : T = U
  · subst T
    by_contra v
    rw [new,old V (Ne.symm v)] at e
    exact fresh i h V (mem_filter.mpr ⟨(mem_insert.mp j).resolve_left (Ne.symm v),g⟩) e.symm
  have z : T ∈ atPt H i := mem_filter.mpr ⟨(mem_insert.mp a).resolve_left t,h⟩
  rw [old T t] at e
  by_cases v : V = U
  · subst V
    rw [new] at e
    exact (fresh i g T z e).elim
  rw [old V v] at e
  exact hb i z (mem_filter.mpr ⟨(mem_insert.mp j).resolve_left v,g⟩) e

theorem reroute (six : X.card = 6) (six' : Y.card = 6) (dis : Disjoint X Y)
    (px : p ∉ X) (py : p ∉ Y) (hz : z ∈ Y)
    (b : Line → Fin 7) (hb : Valid H b)
    (room : d H z < 7)
    (free : ∀ k, ∃ x ∈ X, ∀ T ∈ atPt H x, b T ≠ k)
    (split : ∀ T ∈ Q, T ∈ H ∨ T = {p,z} ∨ ∃ u ∈ X, ∃ v ∈ Y, T = {u,v}) :
    Colorable Q := by
  obtain ⟨k,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show ((atPt H z).image b).card < (univ : Finset (Fin 7)).card by
      rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt room)
  obtain ⟨x,hx,h⟩ := free k
  obtain ⟨c,hc⟩ := augment (U:={x,z}) b hb k (by
    intro i hi T ht e
    rcases mem_insert.mp hi with rfl|a
    · exact h T ht e
    rw [mem_singleton] at a
    subst i
    exact miss (mem_image.mpr ⟨T,ht,e⟩))
  let M := insert ({x,z} : Line) H
  have shape (T) (t : T ∈ Q \ M) : ∃ u v, Goes X Y p x z u v ∧ T = {u,v} := by
    obtain ⟨a,n⟩ := mem_sdiff.mp t
    rcases split T a with m|rfl|⟨u,i,v,j,rfl⟩
    · exact (n (mem_insert_of_mem m)).elim
    · exact ⟨p,z,⟨hz,.inr ⟨rfl,rfl⟩⟩,rfl⟩
    exact ⟨u,v,⟨j,.inl ⟨i,by rintro rfl rfl; exact n (mem_insert_self _ _)⟩⟩,rfl⟩
  obtain ⟨r,hr⟩ := latin six six' dis hx px py shape
  apply EFL13Completion.restrict _ (merge c hc r hr)
  intro T t
  by_cases m : T ∈ M
  · exact mem_union_left _ m
  exact mem_union_right _ (mem_sdiff.mpr ⟨t,m⟩)
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
