module
public import EFL13.BKWResult
@[expose] public section

namespace EFL13M33Three.LeafEdge
open Finset BKW
set_option maxHeartbeats 2600000
variable {α β κ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

/-- In a bipartite graph of maximum degree at most d, the list on one leaf
edge may have size one if every other list has size at least d. -/
theorem prescribe [Nonempty κ] (E : Finset (α × β)) (D : α × β → Finset κ)
    (a : α × β) (leaf : ∀ b ∈ E, a.1 = b.1 → a = b)
    {d : ℕ} (pos : 0 < d)
    (bd : ∀ e ∈ E, max (degL E e.1) (degR E e.2) ≤ d)
    (one : 0 < (D a).card) (big : ∀ e ∈ E, e ≠ a → d ≤ (D e).card) :
    ∃ c : α × β → κ, (∀ e ∈ E, c e ∈ D e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c e ≠ c f := by
  let : Nonempty (Fin d) := ⟨⟨0,pos⟩⟩
  obtain ⟨g,_,proper⟩ := list_edge_colouring E (fun _ => (univ : Finset (Fin d)))
    (fun e h => by simpa only [card_univ,Fintype.card_fin] using bd e h)
  let zero : Fin d := ⟨0,pos⟩
  let σ := Equiv.swap (g a) zero
  let t (e) := σ (g e)
  have ta : (t a).val = 0 := by simp [t,σ,zero]
  have sep (e) (m : e ∈ E) (f) (n : f ∈ E)
      (hit : e.1 = f.1 ∨ e.2 = f.2) (eq : t e = t f) : e = f := by
    by_contra ne
    exact proper e m f n ne hit (σ.injective eq)
  let p (e) := (t e).val
  let q (e) := d - p e
  have cap (e) : p e < d := (t e).isLt
  have step (e f) (h : arc p q e f) :
      (e.1 = f.1 ∧ p e < p f) ∨ (e.2 = f.2 ∧ p f < p e) := by
    rcases h with m | ⟨r,u⟩
    · exact .inl m
    exact .inr ⟨r,lt_of_not_ge (fun v => (not_lt.mpr (Nat.sub_le_sub_left v d)) u)⟩
  have out (e) (m : e ∈ E) : (E.filter (arc p q e)).card < (D e).card := by
    by_cases h : e = a
    · subst e
      have empty : E.filter (arc p q a) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro f n
        obtain ⟨r,s⟩ := mem_filter.mp n
        rcases step a f s with ⟨u,v⟩|⟨_,v⟩
        · exact (ne_of_lt v) (congrArg p (leaf f r u))
        exact (Nat.not_lt_zero _) (show p f < 0 by rwa [show p a = 0 from ta] at v)
      simpa only [empty,card_empty] using one
    have le : (E.filter (arc p q e)).card ≤ (univ.erase (t e)).card := by
      apply card_le_card_of_injOn t
      · intro f n
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro eq
        have u : p f = p e := congrArg Fin.val eq
        rcases step e f (mem_filter.mp n).2 with ⟨_,v⟩|⟨_,v⟩ <;> omega
      intro f n b l eq
      have u : p f = p b := congrArg Fin.val eq
      obtain ⟨r,s⟩ := mem_filter.mp n
      obtain ⟨v,w⟩ := mem_filter.mp l
      apply sep f r b v _ eq
      rcases step e f s with ⟨i,j⟩|⟨i,j⟩ <;> rcases step e b w with ⟨x,y⟩|⟨x,y⟩
      · exact .inl (i.symm.trans x)
      · omega
      · omega
      · exact .inr (i.symm.trans x)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    have := big e m h
    omega
  obtain ⟨c,ok,diff⟩ := kernel_colouring (arc p q) E (fun S _ => stable_kernel p q S)
    E Subset.rfl D out
  refine ⟨c,ok,?_⟩
  intro e m f n ne hit
  have neq : p e ≠ p f := fun eq => ne (sep e m f n hit (Fin.ext eq))
  have := cap e
  have := cap f
  rcases hit with h|h
  · rcases lt_or_gt_of_ne neq with l|l
    · exact diff e m f n (.inl ⟨h,l⟩)
    exact (diff f n e m (.inl ⟨h.symm,l⟩)).symm
  rcases lt_or_gt_of_ne neq with l|l
  · exact (diff f n e m (.inr ⟨h.symm,by unfold q; omega⟩)).symm
  exact diff e m f n (.inr ⟨h,by unfold q; omega⟩)
end EFL13M33Three.LeafEdge
