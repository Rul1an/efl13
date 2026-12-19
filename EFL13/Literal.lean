module
public import EFL13.PairColour
@[expose] public section

namespace EFLLiteral
open Finset EFLPairs

/-- A table for a named set of anchors and the pairs not consumed by an anchor. -/
def Valid {n k : ℕ} (S : Fin k → Line n) (rows : List (Line n × Fin n)) : Prop :=
  (∀ i, ∃ r ∈ rows, r.1 = S i) ∧
  (∀ x y : Fin n, x ≠ y → (∀ i, ¬(x ∈ S i ∧ y ∈ S i)) →
    ∃ r ∈ rows, r.1 = {x,y}) ∧
  (∀ r ∈ rows, ∀ t ∈ rows, r.2 = t.2 → r.1 = t.1 ∨ Disjoint r.1 t.1)

instance {n k : ℕ} (S : Fin k → Line n) (rows : List (Line n × Fin n)) :
    Decidable (Valid S rows) := by unfold Valid; infer_instance

theorem reorder {n k : ℕ} (S : Fin k → Line n) (rows : List (Line n × Fin n))
    (p : Fin k → Fin k) (surj : Function.Surjective p) (cert : Valid S rows) :
    Valid (S ∘ p) rows := by
  refine ⟨fun i => cert.1 (p i), ?_, cert.2.2⟩
  intro x y ne free
  apply cert.2.1 x y ne
  intro i
  obtain ⟨j,rfl⟩ := surj i
  exact free j

/-- Transport a checked table to any linear family whose non-pair lines it represents. -/
theorem transfer {n k : ℕ} [NeZero n] (F : Family n) (A S : Fin k → Line n)
    (e : Equiv.Perm (Fin n)) (rows : List (Line n × Fin n)) (cert : Valid S rows)
    (matchLine : ∀ i x, e x ∈ S i ↔ x ∈ A i)
    (anchors : ∀ i, A i ∈ F ∧ 3 ≤ (A i).card) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, Proper F c := by
  classical
  have named (i : Fin k) : (A i).map e.toEmbedding = S i := by
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    simpa using (matchLine i x).symm
  have table (L : Line n) (hl : L ∈ F) : ∃ r ∈ rows, r.1 = L.map e.toEmbedding := by
    by_cases long : 3 ≤ L.card
    · obtain ⟨i,rfl⟩ := cover L hl long
      rw [named]
      exact cert.1 i
    have low := size L hl
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (show L.card = 2 by omega)
    have free (i : Fin k) : ¬ (e x ∈ S i ∧ e y ∈ S i) := by
      rintro ⟨hx,hy⟩
      have sub : ({x,y} : Line n) ⊆ A i := by
        exact insert_subset_iff.mpr ⟨(matchLine i x).mp hx, singleton_subset_iff.mpr ((matchLine i y).mp hy)⟩
      have cardTwo : ({x,y} : Line n).card = 2 := by simp [ne]
      have different : ({x,y} : Line n) ≠ A i := by
        intro eq
        have := (anchors i).2
        rw [← eq,cardTwo] at this
        omega
      have h := linear _ hl _ (anchors i).1 different
      rw [inter_eq_left.mpr sub,cardTwo] at h
      omega
    simpa using cert.2.1 (e x) (e y) (e.injective.ne ne) free
  let c (L : Line n) : Fin n := if h : L ∈ F then (table L h).choose.2 else 0
  refine ⟨c, ?_⟩
  intro L hl M hm distinct meet same
  obtain ⟨rmem,req⟩ := (table L hl).choose_spec
  obtain ⟨tmem,teq⟩ := (table M hm).choose_spec
  have colors : (table L hl).choose.2 = (table M hm).choose.2 := by simpa [c,hl,hm] using same
  rcases cert.2.2 _ rmem _ tmem colors with eq | dis
  · rw [req,teq] at eq
    exact distinct (map_injective _ eq)
  · obtain ⟨x,hx⟩ := meet
    rw [req,teq] at dis
    exact disjoint_left.mp dis (mem_map.mpr ⟨x,(mem_inter.mp hx).1,rfl⟩)
      (mem_map.mpr ⟨x,(mem_inter.mp hx).2,rfl⟩)

end EFLLiteral
