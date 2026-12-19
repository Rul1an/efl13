module
public import ClaudeM36.RootDefs
@[expose] public section

/-!
# Schakel 3 (algemeen deel): een kleurbewarende σ met σ(E) = E' beeldt de kern af

Uit `col' ∘ σ = col` volgt σ p = p', σ(A) = A', σ(B) = B'; met σ(E) = E' vallen ook de sterlijnen
en de gedwongen paren op elkaar. Daarnaast: exacte klassegroottes van `colOf` bij |A ∩ B| = h.
-/

namespace ClaudeM36
open Finset EFL13Geometry StarIso

section
variable {A B : Line} {p : Fin 13}

theorem col_four (x : Fin 13) : colOf A B p x = 4 ↔ x = p := by
  unfold colOf
  by_cases hx : x = p
  · simp [hx]
  · simp only [hx, ↓reduceIte, iff_false]
    split_ifs <;> decide

theorem mem_A_iff (pA : p ∉ A) (x : Fin 13) : x ∈ A ↔ (colOf A B p x = 1 ∨ colOf A B p x = 3) := by
  unfold colOf
  by_cases hx : x = p
  · subst hx; simp only [pA, ↓reduceIte, false_iff]; decide
  · simp only [hx, ↓reduceIte]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp only [ha, hb, ↓reduceIte] <;> decide

theorem mem_B_iff (pB : p ∉ B) (x : Fin 13) : x ∈ B ↔ (colOf A B p x = 2 ∨ colOf A B p x = 3) := by
  unfold colOf
  by_cases hx : x = p
  · subst hx; simp only [pB, ↓reduceIte, false_iff]; decide
  · simp only [hx, ↓reduceIte]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp only [ha, hb, ↓reduceIte] <;> decide

end

/-- Een kleurbewarende permutatie beeldt een verzameling die door kleuren wordt bepaald af. -/
private theorem map_of_iff (σ : Equiv.Perm (Fin 13)) {S S' : Finset (Fin 13)}
    (h : ∀ x, x ∈ S ↔ σ x ∈ S') : S.map σ.toEmbedding = S' := by
  ext y
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h x).mp hx
  · intro hy; exact ⟨σ.symm y, (h _).mpr (by simpa using hy), by simp⟩

theorem transport {A B A' B' : Line} {p p' : Fin 13} {E E' : Finset (Finset (Fin 13))}
    (σ : Equiv.Perm (Fin 13)) (pA : p ∉ A) (pB : p ∉ B) (pA' : p' ∉ A') (pB' : p' ∉ B')
    (hcol : ∀ x, colOf A' B' p' (σ x) = colOf A B p x)
    (hE : E.image (fun e => e.map σ.toEmbedding) = E') :
    (coreOf A B p E).image (fun L => L.map σ.toEmbedding) = coreOf A' B' p' E' := by
  have hp : σ p = p' := (col_four (σ p)).mp ((hcol p).trans ((col_four p).mpr rfl))
  have hA : A.map σ.toEmbedding = A' := map_of_iff σ (fun x => by
    rw [mem_A_iff pA x, mem_A_iff pA' (σ x), hcol x])
  have hB : B.map σ.toEmbedding = B' := map_of_iff σ (fun x => by
    rw [mem_B_iff pB x, mem_B_iff pB' (σ x), hcol x])
  have ins : ∀ e : Finset (Fin 13), (insert p e).map σ.toEmbedding = insert p' (e.map σ.toEmbedding) := by
    intro e; rw [map_insert]; simp [hp]
  have pair : ∀ x, ({p, x} : Finset (Fin 13)).map σ.toEmbedding = {p', σ x} := by
    intro x; simp [hp]
  have unc : ∀ x, (x ≠ p ∧ ∀ e ∈ E, x ∉ e) ↔ (σ x ≠ p' ∧ ∀ e ∈ E', σ x ∉ e) := by
    intro x
    rw [← hE, ← hp]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_map_equiv, Equiv.symm_apply_apply]
  unfold coreOf
  rw [image_union, image_union, image_insert, image_singleton, hA, hB, image_image, image_image]
  congr 1
  · congr 1
    rw [← hE, image_image]
    exact image_congr (fun e _ => ins e)
  · ext L
    simp only [mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨σ x, (unc x).mp hx, (pair x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨σ.symm y, (unc _).mpr (by simpa using hy), ?_⟩
      rw [pair]; simp

end ClaudeM36
