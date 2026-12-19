module
public import EFL13.BKWResult
@[expose] public section
open Finset
namespace BKW
variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

/-- One right vertex may use lists of length two, even at left degree three.
    Other right vertices may have arbitrarily high degree. -/
theorem oneColumn [Nonempty κ] (G : Finset (α × β)) (Λ : α × β → Finset κ)
    (w : β → ℕ) (z : β)
    (left : ∀ e ∈ G, degL G e.1 ≤ 3)
    (right : ∀ e ∈ G, degR G e.2 ≤ w e.2)
    (width : ∀ e ∈ G, 3 ≤ w e.2 ∨ (e.2 = z ∧ w e.2 = 2))
    (big : ∀ e ∈ G, w e.2 ≤ (Λ e).card) :
    ∃ c : α × β → κ, (∀ e ∈ G, c e ∈ Λ e) ∧
      ∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f := by
  by_cases wz : w z = 2
  swap
  · apply list_edge_colouring
    intro e he
    have := width e he
    rcases this with ok|⟨eq,h⟩
    · exact (max_le ((left e he).trans ok) (right e he)).trans (big e he)
    · exact (wz (eq ▸ h)).elim
  obtain ⟨b,mem,proper⟩ := list_edge_colouring G (fun e => range (max 3 (w e.2)))
    (fun e he => by rw [card_range];exact max_le_max (left e he) (right e he))
  let Z := G.filter (fun f => f.2 = z)
  have size : Z.card ≤ 2 := by
    by_cases h : Z.Nonempty
    · obtain ⟨f,hf⟩ := h
      have lim := right f (mem_filter.mp hf).1
      rw [(mem_filter.mp hf).2,wz] at lim
      exact lim
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty];decide
  obtain ⟨k,hk⟩ : ∃ k ∈ range 3, k ∉ Z.image b := by
    by_contra! h
    have le := (card_le_card (show range 3 ⊆ Z.image b from fun _ m => h _ m)).trans card_image_le
    rw [card_range] at le
    omega
  let q (e : α × β) := Equiv.swap k 2 (b e)
  have bounded (e) (he : e ∈ G) : q e < w e.2 := by
    have bound := mem_range.mp (mem e he)
    have small := mem_range.mp hk.1
    unfold q
    rw [Equiv.swap_apply_def]
    rcases width e he with hi|⟨eq,lo⟩
    · split_ifs <;> omega
    · have diff : b e ≠ k := fun h => hk.2 (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,eq⟩,h⟩)
      split_ifs <;> omega
  have inj (e) (he : e ∈ G) (f) (hf : f ∈ G) (hit : e.1 = f.1 ∨ e.2 = f.2)
      (eq : q e = q f) : e = f := by
    by_contra ne
    exact proper _ he _ hf ne hit ((Equiv.swap k (2 : ℕ)).injective eq)
  let N := G.sup q
  let p (e : α × β) := N - q e
  have lim (e) (he : e ∈ G) : q e ≤ N := le_sup he
  have out (e) (he : e ∈ G) : #(G.filter (arc p q e)) < #(Λ e) := by
    have distinct : Set.InjOn q (↑(G.filter (arc p q e)) : Set (α × β)) := by
      intro f hf g hg eq
      obtain ⟨a,u⟩ := mem_filter.mp hf
      obtain ⟨b',v⟩ := mem_filter.mp hg
      apply inj f a g b' _ eq
      have l := lim e he
      rcases u with ⟨i,j⟩|⟨i,j⟩ <;> rcases v with ⟨t,r⟩|⟨t,r⟩
      · exact Or.inl (i.symm.trans t)
      · unfold p at j;omega
      · unfold p at r;omega
      · exact Or.inr (i.symm.trans t)
    have less : (G.filter (arc p q e)).image q ⊂ range (w e.2) := by
      constructor
      · intro t h
        obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        obtain ⟨a,v⟩ := mem_filter.mp hf
        apply mem_range.mpr
        rcases v with ⟨_,j⟩|⟨i,_⟩
        · have := bounded e he
          unfold p at j
          omega
        · rw [i];exact bounded f a
      · intro h
        obtain ⟨f,hf,eq⟩ := mem_image.mp (h (mem_range.mpr (bounded e he)))
        rcases (mem_filter.mp hf).2 with ⟨_,j⟩|⟨_,j⟩
        · unfold p at j;omega
        · omega
    have lt := card_lt_card less
    rw [card_image_of_injOn distinct,card_range] at lt
    exact lt.trans_le (big e he)
  obtain ⟨c,ok,col⟩ :=
    kernel_colouring (arc p q) G (fun S _ => stable_kernel p q S) G subset_rfl Λ out
  refine ⟨c,ok,?_⟩
  intro e he f hf ne hit
  have d : q e ≠ q f := fun eq => ne (inj e he f hf hit eq)
  have a := lim e he
  have b' := lim f hf
  rcases hit with i|i <;> rcases lt_or_gt_of_ne d with lt|gt
  · exact (col f hf e he (Or.inl ⟨i.symm, by unfold p;omega⟩)).symm
  · exact col e he f hf (Or.inl ⟨i, by unfold p;omega⟩)
  · exact col e he f hf (Or.inr ⟨i,lt⟩)
  · exact (col f hf e he (Or.inr ⟨i.symm,gt⟩)).symm

end BKW
