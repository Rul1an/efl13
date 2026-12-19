module
public import EFL13.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Action.Defs
@[expose] public section

/-!
# Twee quads: een maximale triplester buiten beide quads

Voor een lineaire familie op 13 punten met twee verschillende vierpuntslijnen `A`, `B` en precies
16 triples bestaat een punt `p ∉ A ∪ B` waarvan de triplegraad maximaal is onder **alle** punten
(en minstens 4). Geen dekkings- of profielhypothese nodig buiten deze drie gegevens.

Bewijs: een quadpunt heeft triplegraad ≤ 4 (de triples erdoor zijn, op dat punt na, disjuncte paren
buiten zijn quad: 2·d ≤ 9); het snijpunt van twee snijdende quads heeft ≤ 3 (2·d ≤ |buiten| = 6).
De som van alle triplegraden is 48. Met u = |A ∪ B|, i = |A ∩ B| (u + i = 8) geeft dat
Σ_buiten ≥ 48 − 4(u − i) − 3i > 3(13 − u), dus een buitenpunt met graad ≥ 4 ≥ elke quadgraad.
-/

namespace ClaudeM36
open Finset EFL13Geometry

/-- De triples van een familie. -/
def triples (Q : Family) : Finset Line := Q.filter (fun L => L.card = 3)

/-- Triplegraad van een punt (onder alle triples, niet alleen buitenpunten). -/
def tdeg (Q : Family) (x : Fin 13) : ℕ := ((triples Q).filter (fun T => x ∈ T)).card

theorem triples_card (Q : Family) : (triples Q).card = count Q 3 := rfl

/-- Algemene grens: liggen alle triples door `v` (op `v` na) in `W`, dan `2·tdeg v ≤ |W|`. -/
theorem deg_le (Q : Family) (lin : Linear Q) (v : Fin 13) (W : Finset (Fin 13))
    (h : ∀ T ∈ triples Q, v ∈ T → T.erase v ⊆ W) : 2 * tdeg Q v ≤ W.card := by
  classical
  let S := (triples Q).filter (fun T => v ∈ T)
  have disj : ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → Disjoint (T.erase v) (T'.erase v) := by
    intro T hT T' hT' ne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hTS := mem_filter.mp hT
    have hT'S := mem_filter.mp hT'
    have small := lin T (mem_filter.mp hTS.1).1 T' (mem_filter.mp hT'S.1).1 ne
    have sub : ({v, x} : Finset (Fin 13)) ⊆ T ∩ T' := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_inter.mpr ⟨hTS.2, hT'S.2⟩
      · rw [mem_singleton.mp hy]
        exact mem_inter.mpr ⟨mem_of_mem_erase hx, mem_of_mem_erase hx'⟩
    have two : ({v, x} : Finset (Fin 13)).card = 2 := card_pair (Ne.symm (ne_of_mem_erase hx))
    have := card_le_card sub
    omega
  have each : ∀ T ∈ S, (T.erase v).card = 2 := by
    intro T hT
    have h3 := (mem_filter.mp (mem_filter.mp hT).1).2
    rw [card_erase_of_mem (mem_filter.mp hT).2, h3]
  have total : (S.biUnion (fun T => T.erase v)).card = 2 * S.card := by
    rw [card_biUnion disj, sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]
  have sub : S.biUnion (fun T => T.erase v) ⊆ W := by
    intro x hx
    obtain ⟨T, hT, hx⟩ := mem_biUnion.mp hx
    exact h T (mem_filter.mp hT).1 (mem_filter.mp hT).2 hx
  have := card_le_card sub
  show 2 * S.card ≤ W.card
  omega

/-- Een triple door een punt van een quad heeft verder geen punt van die quad. -/
theorem off_quad (Q : Family) (lin : Linear Q) {A T : Line} (hA : A ∈ Q) (hA4 : A.card = 4)
    (hT : T ∈ triples Q) {v : Fin 13} (hv : v ∈ T) (hvA : v ∈ A) : ∀ x ∈ T.erase v, x ∉ A := by
  intro x hx hxA
  have hT' := mem_filter.mp hT
  have ne : T ≠ A := by
    intro eq
    rw [eq] at hT'
    omega
  have small := lin T hT'.1 A hA ne
  have sub : ({v, x} : Finset (Fin 13)) ⊆ T ∩ A := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_inter.mpr ⟨hv, hvA⟩
    · rw [mem_singleton.mp hy]
      exact mem_inter.mpr ⟨mem_of_mem_erase hx, hxA⟩
  have two : ({v, x} : Finset (Fin 13)).card = 2 := card_pair (Ne.symm (ne_of_mem_erase hx))
  have := card_le_card sub
  omega

/-- Een quadpunt heeft triplegraad hoogstens 4. -/
theorem quad_deg (Q : Family) (lin : Linear Q) {A : Line} (hA : A ∈ Q) (hA4 : A.card = 4)
    {v : Fin 13} (hvA : v ∈ A) : tdeg Q v ≤ 4 := by
  have h := deg_le Q lin v (univ \ A) (fun T hT hv x hx =>
    mem_sdiff.mpr ⟨mem_univ x, off_quad Q lin hA hA4 hT hv hvA x hx⟩)
  rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA4] at h
  omega

/-- Dubbeltelling: de som van de triplegraden over `O` telt de triple-incidenties in `O`. -/
theorem sum_tdeg (Q : Family) (O : Finset (Fin 13)) :
    ∑ x ∈ O, tdeg Q x = ∑ T ∈ triples Q, (O.filter (fun x => x ∈ T)).card := by
  unfold tdeg
  simp only [card_filter]
  exact sum_comm

theorem sum_all (Q : Family) : ∑ x, tdeg Q x = 3 * (triples Q).card := by
  rw [sum_tdeg]
  have each : ∀ T ∈ triples Q, ((univ : Finset (Fin 13)).filter (fun x => x ∈ T)).card = 3 := by
    intro T hT
    rw [filter_mem_eq_inter, univ_inter]
    exact (mem_filter.mp hT).2
  rw [sum_congr rfl each, sum_const, smul_eq_mul, mul_comm]

/-- **Twee-quadsreductie.** Er is een centrum buiten beide quads met maximale triplegraad
onder alle punten; die graad is minstens 4. -/
theorem outside_centre (Q : Family) (lin : Linear Q) {A B : Line} (hA : A ∈ Q) (hB : B ∈ Q)
    (ne : A ≠ B) (hA4 : A.card = 4) (hB4 : B.card = 4) (ht : (triples Q).card = 16) :
    ∃ p, p ∉ A ∧ p ∉ B ∧ 4 ≤ tdeg Q p ∧ ∀ v, tdeg Q v ≤ tdeg Q p := by
  classical
  let U := A ∪ B
  let I := A ∩ B
  let O := univ \ U
  have hUI : U.card + I.card = 8 := by
    show (A ∪ B).card + (A ∩ B).card = 8
    rw [card_union_add_card_inter, hA4, hB4]
  have hI : I.card ≤ 1 := lin A hA B hB ne
  have hIU : I ⊆ U := inter_subset_union
  have hO : O.card = 13 - U.card := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
  -- graad van het snijpunt
  have meet : ∀ v ∈ I, tdeg Q v ≤ 3 := by
    intro v hv
    have hvA := (mem_inter.mp hv).1
    have hvB := (mem_inter.mp hv).2
    have h := deg_le Q lin v O (fun T hT hvT x hx => by
      refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
      intro hxU
      rcases mem_union.mp hxU with hxA | hxB
      · exact off_quad Q lin hA hA4 hT hvT hvA x hx hxA
      · exact off_quad Q lin hB hB4 hT hvT hvB x hx hxB)
    omega
  have quad : ∀ v ∈ U, tdeg Q v ≤ 4 := by
    intro v hv
    rcases mem_union.mp hv with hvA | hvB
    · exact quad_deg Q lin hA hA4 hvA
    · exact quad_deg Q lin hB hB4 hvB
  -- sommen
  have sU : ∑ x ∈ O, tdeg Q x + ∑ x ∈ U, tdeg Q x = 48 := by
    rw [sum_sdiff (subset_univ U), sum_all, ht]
  have sUI : ∑ x ∈ U \ I, tdeg Q x + ∑ x ∈ I, tdeg Q x = ∑ x ∈ U, tdeg Q x := sum_sdiff hIU
  have bR : ∑ x ∈ U \ I, tdeg Q x ≤ (U \ I).card * 4 := by
    have := sum_le_card_nsmul (U \ I) (tdeg Q) 4 (fun x hx => quad x (mem_sdiff.mp hx).1)
    simpa [smul_eq_mul] using this
  have bI : ∑ x ∈ I, tdeg Q x ≤ I.card * 3 := by
    have := sum_le_card_nsmul I (tdeg Q) 3 meet
    simpa [smul_eq_mul] using this
  have cR : (U \ I).card = U.card - I.card := card_sdiff_of_subset hIU
  have hU : U.card ≤ 8 := by omega
  have big : ∑ x ∈ O, (fun _ => 3) x < ∑ x ∈ O, tdeg Q x := by
    rw [sum_const, smul_eq_mul, hO]
    omega
  obtain ⟨x, hxO, hx⟩ := exists_lt_of_sum_lt big
  obtain ⟨p, hpO, hmax⟩ := exists_max_image O (tdeg Q) ⟨x, hxO⟩
  have hp4 : 4 ≤ tdeg Q p := le_trans (Nat.succ_le_of_lt (by simpa using hx)) (hmax x hxO)
  have hpU := (mem_sdiff.mp hpO).2
  refine ⟨p, fun h => hpU (mem_union_left _ h), fun h => hpU (mem_union_right _ h), hp4, ?_⟩
  intro v
  by_cases hv : v ∈ U
  · exact le_trans (quad v hv) hp4
  · exact hmax v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)

/-- Uit het profiel: twee verschillende quads bestaan. -/
theorem two_quads (Q : Family) (h : count Q 4 = 2) :
    ∃ A ∈ Q, ∃ B ∈ Q, A ≠ B ∧ A.card = 4 ∧ B.card = 4 := by
  obtain ⟨A, B, ne, eq⟩ := card_eq_two.mp h
  have hA : A ∈ Q.filter (fun L => L.card = 4) := by rw [eq]; simp
  have hB : B ∈ Q.filter (fun L => L.card = 4) := by rw [eq]; simp
  exact ⟨A, (mem_filter.mp hA).1, B, (mem_filter.mp hB).1, ne, (mem_filter.mp hA).2,
    (mem_filter.mp hB).2⟩

end ClaudeM36
