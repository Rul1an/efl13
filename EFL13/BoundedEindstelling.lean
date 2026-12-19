module
public import EFL13.BoundedUniverseel
@[expose] public section

/-!
# De eindstelling: `k` kleuren voor begrensde rang, zonder resthypothese

Voor een eindige lineaire familie met lijnen van hoogstens `r ≥ 4` punten, puntgraden hoogstens `k`,
`k ≥ r(r-1) + 1` en hoogstens `2k` lijnen bestaat een lijnkleuring met `k` kleuren. Het bewijs splitst op het
bestaan van een lijn die alle andere snijdt: dan `universele_lijn`, anders `TutteLean.lijnkleuring`
(het koppelingslemma).
-/

namespace UniverseelLean

variable {V : Type*} [DecidableEq V]

/-- **Eindstelling.** -/
theorem kleuring_begrensde_rang (F : Finset (Finset V)) (r k : ℕ) (hr : 4 ≤ r)
    (lin : EFLResearch.LinearOn F) (rank : ∀ a ∈ F, a.card ≤ r)
    (hdeg : ∀ x, EFLResearch.deg F x ≤ k) (hQ : r * (r - 1) + 1 ≤ k) (hm : F.card ≤ 2 * k) :
    ∃ c : Finset V → ℕ, (∀ a ∈ F, c a < k) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  by_cases h : ∃ a, TutteLean.Universeel F a
  · obtain ⟨L, hL⟩ := h
    refine universele_lijn F r k hL lin rank hdeg ?_ hm
    have h1 := Nat.mul_le_mul_right (r - 1) (rank L hL.1)
    omega
  · refine TutteLean.lijnkleuring F r k hr lin rank hdeg hQ hm (fun _ a ha => ?_)
    by_contra hno
    exact h ⟨a, ha, fun b hb hne hd => hno ⟨b, hb, hne, hd⟩⟩

/-- **Op `n` punten.** Lijnen van 2 tot `r` punten op `Fin n`, `r ≥ 4`, `n ≥ r(r-1) + 1`, hoogstens `2n` lijnen:
een lijnkleuring met `n` kleuren. De graadgrens volgt uit lineariteit. -/
theorem kleuring_op_n_punten (n r : ℕ) (F : Finset (Finset (Fin n))) (hr : 4 ≤ r)
    (two : ∀ a ∈ F, 2 ≤ a.card) (rank : ∀ a ∈ F, a.card ≤ r)
    (lin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hQ : r * (r - 1) + 1 ≤ n) (hm : F.card ≤ 2 * n) :
    ∃ c : Finset (Fin n) → ℕ, (∀ a ∈ F, c a < n) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have lin' := TutteLean.linearOn_of_card_inter_le F lin
  refine kleuring_begrensde_rang F r n hr lin' rank (fun x => ?_) hQ hm
  have hd := TutteLean.deg_lt_card F lin' two x
  rw [Fintype.card_fin] at hd
  omega

end UniverseelLean

