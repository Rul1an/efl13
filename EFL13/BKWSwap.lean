module
public import EFL13.BKWReach
@[expose] public section

/-!
# Onderdeel 1C, deel 3: left/right symmetry

`peel_core` needs a left vertex of maximum degree; if the maximum is only attained on the
right we apply it to the mirrored graph `E.image Prod.swap` and mirror the result back.
-/

open Finset

namespace BKW

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma mem_swap {s : Finset (α × β)} {x : β × α} : x ∈ s.image Prod.swap ↔ x.swap ∈ s := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    simpa using hy
  · intro h
    exact mem_image.2 ⟨x.swap, h, Prod.swap_swap x⟩

lemma degL_swap (E : Finset (α × β)) (b : β) : degL (E.image Prod.swap) b = degR E b := by
  unfold degL degR
  rw [filter_image, card_image_of_injective _ Prod.swap_injective]
  rfl

lemma degR_swap (E : Finset (α × β)) (a : α) : degR (E.image Prod.swap) a = degL E a := by
  unfold degL degR
  rw [filter_image, card_image_of_injective _ Prod.swap_injective]
  rfl

lemma maxdeg_swap (E : Finset (α × β)) : maxdeg (E.image Prod.swap) = maxdeg E := by
  unfold maxdeg
  rw [sup_image]
  congr 1
  funext e
  simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, degL_swap, degR_swap]
  exact max_comm _ _

lemma peel_swap {E : Finset (α × β)} {Δ : ℕ} {M : Finset (β × α)} {TU : Finset β}
    {TW : Finset α} (P : Peel (E.image Prod.swap) Δ M TU TW) :
    Peel E Δ (M.image Prod.swap) TW TU where
  sub := fun x hx => by
    have := P.sub (mem_swap.1 hx)
    rw [mem_swap, Prod.swap_swap] at this
    exact this
  ne := P.ne.image _
  matchL := fun e he f hf h =>
    Prod.swap_injective (P.matchR _ (mem_swap.1 he) _ (mem_swap.1 hf) h)
  matchR := fun e he f hf h =>
    Prod.swap_injective (P.matchL _ (mem_swap.1 he) _ (mem_swap.1 hf) h)
  top := fun e he => (P.top _ (mem_swap.1 he)).symm
  coverU := fun a ha => by
    obtain ⟨e, he, rfl⟩ := P.coverW a ha
    exact ⟨e.swap, mem_image_of_mem _ he, rfl⟩
  coverW := fun b hb => by
    obtain ⟨e, he, rfl⟩ := P.coverU b hb
    exact ⟨e.swap, mem_image_of_mem _ he, rfl⟩
  indep := fun f hf h1 h2 =>
    P.indep f.swap (mem_image_of_mem _ hf) h2 h1
  degU := fun a ha => by rw [← degR_swap]; exact P.degW a ha
  degW := fun b hb => by rw [← degL_swap]; exact P.degU b hb
  hotU := fun f hf h1 h2 => by
    obtain ⟨e, he, he1⟩ := P.hotW f.swap (mem_image_of_mem _ hf) h1 (by rw [degL_swap]; exact h2)
    exact ⟨e.swap, mem_image_of_mem _ he, he1⟩
  hotW := fun f hf h1 h2 => by
    obtain ⟨e, he, he1⟩ := P.hotU f.swap (mem_image_of_mem _ hf) h1 (by rw [degR_swap]; exact h2)
    exact ⟨e.swap, mem_image_of_mem _ he, he1⟩

/-- Every nonempty edge set admits a peeling step. -/
theorem peel_exists (E : Finset (α × β)) (hE : E.Nonempty) :
    ∃ M TU TW, Peel E (maxdeg E) M TU TW := by
  obtain ⟨e, he, hmax⟩ := exists_mem_eq_sup E hE (fun e => max (degL E e.1) (degR E e.2))
  rcases max_choice (degL E e.1) (degR E e.2) with h | h
  · exact peel_core E ⟨e, he, by rw [maxdeg, hmax, h]⟩
  · obtain ⟨M, TU, TW, hP⟩ := peel_core (E.image Prod.swap)
      ⟨e.swap, mem_image_of_mem _ he, by
        rw [maxdeg_swap, Prod.fst_swap, degL_swap, maxdeg, hmax, h]⟩
    exact ⟨M.image Prod.swap, TW, TU, peel_swap (by rw [maxdeg_swap] at hP; exact hP)⟩

end BKW

