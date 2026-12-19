module
public import EFL13.R6.H6Bridge
@[expose] public section

/-!
# Universele 6-kleuringsstelling voor 6-punts lineaire ruimten met `r ≤ 3` (`H6ColorR3`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Verlengt `EFL13Rank6.space6_r2_six_colorable` (`H6Color` + `H6Bridge`, al bewezen voor `r ≤ 2`)
naar `r ≤ 3` met hoogstens 5 ankers (`anc : Finset (Fin 6) → Option (Fin 5)`):

* `space6_r3_six_colorable`: elke `LinearSpace6 S` met puntdisjuncte ankerklassen
  `anc : Finset (Fin 6) → Option (Fin 5)` is geldig 6-kleurbaar in `Fin 6`, **tenzij**
  `IsPaschK7 S anc` (`4` driepuntslijnen en `3` tweepuntslijnen die alle drie hetzelfde anker delen).
* `hp_sub_r3_six_colorable`: directe brug naar deelverzamelingen `H ⊆ Hp F L` op een willekeurige
  6-punts buitenverzameling `Y ⊆ univ \ L` voor een 5-lijn `L`.
* `not_paschK7_of_deg_ge4`: zodra een punt `y ∈ Y` graad `≥ 4` heeft in `H_Y`, geldt `¬ IsPaschK7`.
* `swap_avoids_paschK7`: één punt van `Z` ruilen met een punt van `Y` vermijdt `Pasch_K7` altijd.
* `spread_color6`: als `H_Y` `d_Y(y) = 5` heeft voor alle `y ∈ Y` en kleur `5 : Fin 6` ongebruikt is,
  herkleuren we 3 disjuncte randen van 3 distincte kleuren naar kleur `5` (zodat die 3 kleuren op
  telkens 2 punten van `Y` ontbreken).
-/

namespace EFL13Rank5
open Finset LL EFL13Rank6

/-! ## 1. Definitie van `Pasch_K7` en permutatietransport voor `Option (Fin 5)` -/

/-- `Pasch_K7`: precies 3 tweepuntslijnen en 4 driepuntslijnen, waarbij alle 3 paren op één anker liggen. -/
def IsPaschK7 (S : Finset (Finset (Fin 6))) (anc : Finset (Fin 6) → Option (Fin 5)) : Prop :=
  ∃ k : Fin 5,
    (S.filter (fun M => M.card = 2)).card = 3 ∧
    (S.filter (fun M => M.card = 3)).card = 4 ∧
    ∀ M ∈ S, M.card = 2 → anc M = some k

theorem isPaschK7_perm {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 5)) (π : Equiv.Perm (Fin 6)) :
    IsPaschK7 (S.image (fun M => M.map π.toEmbedding))
      (fun M' => anc (M'.map π.symm.toEmbedding)) ↔ IsPaschK7 S anc := by
  have hinv : ∀ A : Finset (Fin 6), (A.map π.toEmbedding).map π.symm.toEmbedding = A := by
    intro A; ext z; simp
  have hinj : Set.InjOn (fun M : Finset (Fin 6) => M.map π.toEmbedding) S := by
    intro A _ B _ h
    have := congrArg (fun C => C.map π.symm.toEmbedding) h
    simpa [hinv] using this
  have hcard_f : ∀ n : ℕ,
      ((S.image (fun M => M.map π.toEmbedding)).filter (fun M' => M'.card = n)).card =
        (S.filter (fun M => M.card = n)).card := by
    intro n
    have heq : (S.image (fun M => M.map π.toEmbedding)).filter (fun M' => M'.card = n) =
        (S.filter (fun M => M.card = n)).image (fun M => M.map π.toEmbedding) := by
      ext M'
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hc⟩
        exact ⟨M, ⟨hM, by rwa [card_map] at hc⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hc⟩, rfl⟩
        exact ⟨⟨M, hM, rfl⟩, by rwa [card_map]⟩
    rw [heq, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  constructor
  · rintro ⟨k, h2, h3, hall⟩
    refine ⟨k, by rwa [← hcard_f 2], by rwa [← hcard_f 3], ?_⟩
    intro M hM hM2
    have := hall (M.map π.toEmbedding) (mem_image.2 ⟨M, hM, rfl⟩) (by rw [card_map]; exact hM2)
    dsimp only at this
    rwa [hinv] at this
  · rintro ⟨k, h2, h3, hall⟩
    refine ⟨k, by rw [hcard_f 2]; exact h2, by rw [hcard_f 3]; exact h3, ?_⟩
    intro M' hM' hM'2
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    dsimp only
    rw [hinv]
    exact hall M hM (by rwa [card_map] at hM'2)

theorem six_col5_of_perm {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 5)) (π : Equiv.Perm (Fin 6))
    (hcol : ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M' ∈ S.image (fun M => M.map π.toEmbedding),
      ∀ N' ∈ S.image (fun M => M.map π.toEmbedding),
      M' ≠ N' →
      (¬ Disjoint M' N' ∨ ∃ k, anc (M'.map π.symm.toEmbedding) = some k ∧
        anc (N'.map π.symm.toEmbedding) = some k) →
      c M' ≠ c N') :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  obtain ⟨c, hc⟩ := hcol
  refine ⟨fun M => c (M.map π.toEmbedding), ?_⟩
  have hinv : ∀ A : Finset (Fin 6), (A.map π.toEmbedding).map π.symm.toEmbedding = A := by
    intro A; ext z; simp
  intro M hM N hN hne hconf
  have hne' : M.map π.toEmbedding ≠ N.map π.toEmbedding := fun h =>
    hne (by have := congrArg (fun C => C.map π.symm.toEmbedding) h; simpa [hinv] using this)
  apply hc _ (mem_image.2 ⟨M, hM, rfl⟩) _ (mem_image.2 ⟨N, hN, rfl⟩) hne'
  rcases hconf with hnd | ⟨k, h1, h2⟩
  · left; rwa [disjoint_map]
  · right; exact ⟨k, by rw [hinv]; exact h1, by rw [hinv]; exact h2⟩

theorem anc5_disj_perm {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    (π : Equiv.Perm (Fin 6)) :
    ∀ M' ∈ S.image (fun M => M.map π.toEmbedding),
    ∀ N' ∈ S.image (fun M => M.map π.toEmbedding),
    M' ≠ N' → ∀ k, anc (M'.map π.symm.toEmbedding) = some k →
      anc (N'.map π.symm.toEmbedding) = some k → Disjoint M' N' := by
  have hinv : ∀ A : Finset (Fin 6), (A.map π.toEmbedding).map π.symm.toEmbedding = A := by
    intro A; ext z; simp
  intro M' hM' N' hN' hne k h1 h2
  obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
  obtain ⟨N, hN, rfl⟩ := mem_image.1 hN'
  rw [hinv] at h1 h2
  rw [disjoint_map]
  exact hdisj M hM N hN (fun h => hne (by rw [h])) k h1 h2

private theorem color_of_line_list5 {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 5))
    (lines : List (Finset (Fin 6)))
    (hS_sub : ∀ M ∈ S, M ∈ lines)
    (cols : Fin lines.length → Fin 6)
    (hdisj : ∀ i j : Fin lines.length, i ≠ j → cols i = cols j →
      Disjoint (lines.get i) (lines.get j))
    (hanc : ∀ i j : Fin lines.length, i.val < j.val → cols i = cols j →
      lines.get i ∈ S → lines.get j ∈ S →
      ∀ k, ¬ (anc (lines.get i) = some k ∧ anc (lines.get j) = some k)) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  let col : Finset (Fin 6) → Fin 6 := fun M =>
    if h : ∃ i : Fin lines.length, lines.get i = M then cols (Classical.choose h) else 0
  refine ⟨col, ?_⟩
  intro M hMS N hNS hne hconf hEq
  have hM : ∃ i : Fin lines.length, lines.get i = M := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hS_sub M hMS); exact ⟨i, hi⟩
  have hN : ∃ j : Fin lines.length, lines.get j = N := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (hS_sub N hNS); exact ⟨j, hj⟩
  set i := Classical.choose hM
  set j := Classical.choose hN
  have hi : lines.get i = M := Classical.choose_spec hM
  have hj : lines.get j = N := Classical.choose_spec hN
  have hij : i ≠ j := fun h => hne (hi.symm.trans ((congrArg lines.get h).trans hj))
  have hcEq : cols i = cols j := by
    simpa only [col, dite_eq_left hM, dite_eq_left hN] using hEq
  rcases hconf with hnd | ⟨k, hk1, hk2⟩
  · exact hnd (hi ▸ hj ▸ hdisj i j hij hcEq)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hanc i j hlt hcEq (hi ▸ hMS) (hj ▸ hNS) k ⟨hi ▸ hk1, hj ▸ hk2⟩
    · exact hanc j i hgt hcEq.symm (hj ▸ hNS) (hi ▸ hMS) k ⟨hj ▸ hk2, hi ▸ hk1⟩

private theorem not_same_of_non_disj {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {A B C : Finset (Fin 6)} (_hAS : A ∈ S) (hBS : B ∈ S) (hCS : C ∈ S)
    (hBC : B ≠ C) (hnd : ¬ Disjoint B C)
    (hAB : ∃ k, anc A = some k ∧ anc B = some k)
    (hAC : ∃ k, anc A = some k ∧ anc C = some k) : False := by
  obtain ⟨k1, hA1, hB1⟩ := hAB
  obtain ⟨k2, hA2, hC2⟩ := hAC
  have hk : k1 = k2 := Option.some.inj (hA1.symm.trans hA2)
  subst hk
  exact hnd (hdisj B hBS C hCS hBC k1 hB1 hC2)

/-- Als `k₀` drie lijnen `{E1, E2, E3}` draagt die `Fin 6` partitiëren, kan geen vierde lijn
hetzelfde anker `k₀` hebben. -/
private theorem anc_ne_of_cover6 {S : Finset (Finset (Fin 6))}
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {E1 E2 E3 M : Finset (Fin 6)} {k₀ : Fin 5}
    (h1 : E1 ∈ S) (h2 : E2 ∈ S) (h3 : E3 ∈ S) (hM : M ∈ S)
    (ha1 : anc E1 = some k₀) (ha2 : anc E2 = some k₀) (ha3 : anc E3 = some k₀)
    (hcov : E1 ∪ E2 ∪ E3 = univ) (hMne : M.Nonempty)
    (hne1 : M ≠ E1) (hne2 : M ≠ E2) (hne3 : M ≠ E3) : anc M ≠ some k₀ := by
  intro haM
  obtain ⟨x, hxM⟩ := hMne
  have hxU : x ∈ E1 ∪ E2 ∪ E3 := by rw [hcov]; exact mem_univ x
  simp only [mem_union] at hxU
  rcases hxU with (hx | hx) | hx
  · exact disjoint_left.1 (hdisj M hM E1 h1 hne1 k₀ haM ha1) hxM hx
  · exact disjoint_left.1 (hdisj M hM E2 h2 hne2 k₀ haM ha2) hxM hx
  · exact disjoint_left.1 (hdisj M hM E3 h3 hne3 k₀ haM ha3) hxM hx

/-! ## 2. Tak `r ≤ 2`: directe aanroep van `EFL13Rank6.space6_r2_six_colorable` -/

theorem space6_r2_of_fin5 {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hcard : ∀ k : Fin 5, (S.filter (fun M => anc M = some k)).card ≤ 2)
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  let anc6 : Finset (Fin 6) → Option (Fin 6) := fun M => (anc M).map Fin.castSucc
  have hcard6 : ∀ k : Fin 6, (S.filter (fun M => anc6 M = some k)).card ≤ 2 := by
    intro k
    by_cases hk : k.val < 5
    · let k5 : Fin 5 := ⟨k.val, hk⟩
      have hfilt : S.filter (fun M => anc6 M = some k) = S.filter (fun M => anc M = some k5) := by
        ext M
        simp only [mem_filter, anc6]
        constructor
        · rintro ⟨hM, h⟩
          cases hM' : anc M with
          | none => simp [hM'] at h
          | some j =>
            simp only [hM', Option.map_some, Option.some.injEq] at h
            exact ⟨hM, congrArg some (Fin.ext (by simpa [k5] using congrArg Fin.val h))⟩
        · rintro ⟨hM, h⟩
          rw [h]
          exact ⟨hM, congrArg some (Fin.ext rfl)⟩
      rw [hfilt]; exact hcard k5
    · have hemp : S.filter (fun M => anc6 M = some k) = ∅ := by
        ext M; simp only [mem_filter, notMem_empty, iff_false, not_and, anc6]
        intro _ h
        cases hM' : anc M with
        | none => simp [hM'] at h
        | some j =>
          simp only [hM', Option.map_some, Option.some.injEq] at h
          have := congrArg Fin.val h
          simp at this
          omega
      rw [hemp]; simp
  have hdisj6 : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k : Fin 6,
      anc6 M = some k → anc6 N = some k → Disjoint M N := by
    intro M hM N hN hne k h1 h2
    cases haM : anc M with
    | none => simp [anc6, haM] at h1
    | some j1 =>
      cases haN : anc N with
      | none => simp [anc6, haN] at h2
      | some j2 =>
        simp only [anc6, haM, haN, Option.map_some, Option.some.injEq] at h1 h2
        have hj : j1 = j2 := Fin.castSucc_injective 5 (h1.trans h2.symm)
        subst hj
        exact hdisj M hM N hN hne j1 haM haN
  obtain ⟨c, hc⟩ := space6_r2_six_colorable hS anc6 hcard6 hdisj6
  refine ⟨c, fun M hM N hN hne hconf => hc M hM N hN hne ?_⟩
  rcases hconf with hnd | ⟨k, h1, h2⟩
  · exact Or.inl hnd
  · exact Or.inr ⟨k.castSucc, by simp [anc6, h1], by simp [anc6, h2]⟩

/-! ## 3. Geval `K₆` met `r ≤ 3` (via 6 eenfactorisaties + 4-randen-C₆-herkleuring) -/

private def k6OfacM : Fin 6 → Fin 6 → Fin 6 → Fin 5
  | 0, 0, 1 => 0 | 0, 0, 2 => 1 | 0, 0, 3 => 2 | 0, 0, 4 => 3 | 0, 0, 5 => 4
  | 0, 1, 0 => 0 | 0, 1, 2 => 4 | 0, 1, 3 => 3 | 0, 1, 4 => 1 | 0, 1, 5 => 2
  | 0, 2, 0 => 1 | 0, 2, 1 => 4 | 0, 2, 3 => 0 | 0, 2, 4 => 2 | 0, 2, 5 => 3
  | 0, 3, 0 => 2 | 0, 3, 1 => 3 | 0, 3, 2 => 0 | 0, 3, 4 => 4 | 0, 3, 5 => 1
  | 0, 4, 0 => 3 | 0, 4, 1 => 1 | 0, 4, 2 => 2 | 0, 4, 3 => 4 | 0, 4, 5 => 0
  | 0, 5, 0 => 4 | 0, 5, 1 => 2 | 0, 5, 2 => 3 | 0, 5, 3 => 1 | 0, 5, 4 => 0
  | 1, 0, 1 => 0 | 1, 0, 2 => 1 | 1, 0, 3 => 2 | 1, 0, 4 => 3 | 1, 0, 5 => 4
  | 1, 1, 0 => 0 | 1, 1, 2 => 3 | 1, 1, 3 => 4 | 1, 1, 4 => 2 | 1, 1, 5 => 1
  | 1, 2, 0 => 1 | 1, 2, 1 => 3 | 1, 2, 3 => 0 | 1, 2, 4 => 4 | 1, 2, 5 => 2
  | 1, 3, 0 => 2 | 1, 3, 1 => 4 | 1, 3, 2 => 0 | 1, 3, 4 => 1 | 1, 3, 5 => 3
  | 1, 4, 0 => 3 | 1, 4, 1 => 2 | 1, 4, 2 => 4 | 1, 4, 3 => 1 | 1, 4, 5 => 0
  | 1, 5, 0 => 4 | 1, 5, 1 => 1 | 1, 5, 2 => 2 | 1, 5, 3 => 3 | 1, 5, 4 => 0
  | 2, 0, 1 => 0 | 2, 0, 2 => 1 | 2, 0, 3 => 2 | 2, 0, 4 => 3 | 2, 0, 5 => 4
  | 2, 1, 0 => 0 | 2, 1, 2 => 4 | 2, 1, 3 => 1 | 2, 1, 4 => 2 | 2, 1, 5 => 3
  | 2, 2, 0 => 1 | 2, 2, 1 => 4 | 2, 2, 3 => 3 | 2, 2, 4 => 0 | 2, 2, 5 => 2
  | 2, 3, 0 => 2 | 2, 3, 1 => 1 | 2, 3, 2 => 3 | 2, 3, 4 => 4 | 2, 3, 5 => 0
  | 2, 4, 0 => 3 | 2, 4, 1 => 2 | 2, 4, 2 => 0 | 2, 4, 3 => 4 | 2, 4, 5 => 1
  | 2, 5, 0 => 4 | 2, 5, 1 => 3 | 2, 5, 2 => 2 | 2, 5, 3 => 0 | 2, 5, 4 => 1
  | 3, 0, 1 => 0 | 3, 0, 2 => 1 | 3, 0, 3 => 2 | 3, 0, 4 => 3 | 3, 0, 5 => 4
  | 3, 1, 0 => 0 | 3, 1, 2 => 2 | 3, 1, 3 => 3 | 3, 1, 4 => 4 | 3, 1, 5 => 1
  | 3, 2, 0 => 1 | 3, 2, 1 => 2 | 3, 2, 3 => 4 | 3, 2, 4 => 0 | 3, 2, 5 => 3
  | 3, 3, 0 => 2 | 3, 3, 1 => 3 | 3, 3, 2 => 4 | 3, 3, 4 => 1 | 3, 3, 5 => 0
  | 3, 4, 0 => 3 | 3, 4, 1 => 4 | 3, 4, 2 => 0 | 3, 4, 3 => 1 | 3, 4, 5 => 2
  | 3, 5, 0 => 4 | 3, 5, 1 => 1 | 3, 5, 2 => 3 | 3, 5, 3 => 0 | 3, 5, 4 => 2
  | 4, 0, 1 => 0 | 4, 0, 2 => 1 | 4, 0, 3 => 2 | 4, 0, 4 => 3 | 4, 0, 5 => 4
  | 4, 1, 0 => 0 | 4, 1, 2 => 3 | 4, 1, 3 => 1 | 4, 1, 4 => 4 | 4, 1, 5 => 2
  | 4, 2, 0 => 1 | 4, 2, 1 => 3 | 4, 2, 3 => 4 | 4, 2, 4 => 2 | 4, 2, 5 => 0
  | 4, 3, 0 => 2 | 4, 3, 1 => 1 | 4, 3, 2 => 4 | 4, 3, 4 => 0 | 4, 3, 5 => 3
  | 4, 4, 0 => 3 | 4, 4, 1 => 4 | 4, 4, 2 => 2 | 4, 4, 3 => 0 | 4, 4, 5 => 1
  | 4, 5, 0 => 4 | 4, 5, 1 => 2 | 4, 5, 2 => 0 | 4, 5, 3 => 3 | 4, 5, 4 => 1
  | 5, 0, 1 => 0 | 5, 0, 2 => 1 | 5, 0, 3 => 2 | 5, 0, 4 => 3 | 5, 0, 5 => 4
  | 5, 1, 0 => 0 | 5, 1, 2 => 2 | 5, 1, 3 => 4 | 5, 1, 4 => 1 | 5, 1, 5 => 3
  | 5, 2, 0 => 1 | 5, 2, 1 => 2 | 5, 2, 3 => 3 | 5, 2, 4 => 4 | 5, 2, 5 => 0
  | 5, 3, 0 => 2 | 5, 3, 1 => 4 | 5, 3, 2 => 3 | 5, 3, 4 => 0 | 5, 3, 5 => 1
  | 5, 4, 0 => 3 | 5, 4, 1 => 1 | 5, 4, 2 => 4 | 5, 4, 3 => 0 | 5, 4, 5 => 2
  | 5, 5, 0 => 4 | 5, 5, 1 => 3 | 5, 5, 2 => 0 | 5, 5, 3 => 1 | 5, 5, 4 => 2
  | _, _, _ => 0

private noncomputable def k6Ofac5 (k : Fin 6) (M : Finset (Fin 6)) : Fin 5 :=
  match M.toList with
  | [u, v] => k6OfacM k u v
  | _ => 0

private theorem k6OfacM_symm : ∀ k u v : Fin 6, k6OfacM k u v = k6OfacM k v u := by decide

private theorem k6OfacM_proper :
    ∀ k u v w : Fin 6, u ≠ v → u ≠ w → v ≠ w → k6OfacM k u v ≠ k6OfacM k u w := by decide

private theorem k6Ofac5_pair (k : Fin 6) {u v : Fin 6} (huv : u ≠ v) :
    k6Ofac5 k ({u, v} : Finset (Fin 6)) = k6OfacM k u v := by
  unfold k6Ofac5
  have hlen : ({u, v} : Finset (Fin 6)).toList.length = 2 := by
    rw [length_toList, card_pair huv]
  match hl : ({u, v} : Finset (Fin 6)).toList with
  | [a, b] =>
    have ha : a ∈ ({u, v} : Finset (Fin 6)) := mem_toList.1 (by rw [hl]; simp)
    have hb : b ∈ ({u, v} : Finset (Fin 6)) := mem_toList.1 (by rw [hl]; simp)
    have hnd : ([a, b] : List (Fin 6)).Nodup := hl ▸ nodup_toList _
    have hab : a ≠ b := by simpa using hnd
    rcases mem_insert.1 ha with ha | ha
    · rw [ha] at hab ⊢
      rcases mem_insert.1 hb with hb | hb
      · exact absurd hb.symm hab
      · rw [mem_singleton.1 hb]
    · rw [mem_singleton.1 ha] at hab ⊢
      rcases mem_insert.1 hb with hb | hb
      · rw [hb]; exact k6OfacM_symm k v u
      · exact absurd (mem_singleton.1 hb).symm hab
  | [] => simp [hl] at hlen
  | [_] => simp [hl] at hlen
  | _ :: _ :: _ :: _ => simp [hl] at hlen

private theorem k6Ofac5_proper (k : Fin 6) {M N : Finset (Fin 6)}
    (hM2 : M.card = 2) (hN2 : N.card = 2) (hne : M ≠ N) (hnd : ¬ Disjoint M N) :
    k6Ofac5 k M ≠ k6Ofac5 k N := by
  obtain ⟨u, huM, huN⟩ := not_disjoint_iff.1 hnd
  obtain ⟨v, hvM, hvu⟩ := exists_mem_ne (s := M) (by omega) u
  obtain ⟨w, hwN, hwu⟩ := exists_mem_ne (s := N) (by omega) u
  have hMeq : M = {u, v} := (eq_of_subset_of_card_le (by
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    · exact huM
    · rw [mem_singleton.1 hz]; exact hvM) (by rw [hM2, card_pair hvu.symm])).symm
  have hNeq : N = {u, w} := (eq_of_subset_of_card_le (by
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    · exact huN
    · rw [mem_singleton.1 hz]; exact hwN) (by rw [hN2, card_pair hwu.symm])).symm
  have hvw : v ≠ w := fun h => hne (hMeq.trans (by rw [h]; exact hNeq.symm))
  rw [hMeq, hNeq, k6Ofac5_pair k hvu.symm, k6Ofac5_pair k hwu.symm]
  exact k6OfacM_proper k u v w hvu.symm hwu.symm hvw

private def k6ConfTwoBool : Bool :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun a =>
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun b =>
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun c =>
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun d =>
    if a != b && a != c && a != d && b != c && b != d && c != d then
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).countP
        (fun k => k6OfacM k a b == k6OfacM k c d) == 2
    else true

private theorem k6ConfTwoBool_ok : k6ConfTwoBool = true := by decide

private theorem bit_and_zero_of_and_zero {m1 m2 k : Nat}
    (h0 : m1 &&& m2 = 0) (h1 : (m1 >>> k) &&& 1 = 1) (h2 : (m2 >>> k) &&& 1 = 1) : False := by
  have ht0 : (m1 &&& m2).testBit k = false := by rw [h0]; simp
  rw [Nat.testBit_and] at ht0
  have ht1 : m1.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h1]; rfl
  have ht2 : m2.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h2]; rfl
  rw [ht1, ht2] at ht0
  simp at ht0

private def perm6L (f g : List (Fin 6))
    (h1 : ∀ x : Fin 6, g.getD (f.getD x.val 0).val 0 = x)
    (h2 : ∀ x : Fin 6, f.getD (g.getD x.val 0).val 0 = x) :
    Equiv.Perm (Fin 6) :=
  ⟨fun x => f.getD x.val 0, fun x => g.getD x.val 0, h1, h2⟩

/-- Als twee disjuncte randen dezelfde kleur hebben in `F_k`, dan heeft het derde disjuncte paar
noodzakelijk diezelfde kleur (10-regelig bewijs uit `k6OfacM_proper`, zonder `decide`). -/
private theorem k6OfacM_third
    (k a b c d e f : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (hEq : k6OfacM k a b = k6OfacM k c d) : k6OfacM k a b = k6OfacM k e f := by
  let S : Finset (Fin 6) := univ.erase e
  have hinj : Set.InjOn (fun u => k6OfacM k e u) S := by
    intro u hu v hv huv
    by_contra hne
    exact k6OfacM_proper k e u v (ne_of_mem_erase hu).symm (ne_of_mem_erase hv).symm hne huv
  have himg : S.image (fun u => k6OfacM k e u) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ e)]
    simp
  have hmem : k6OfacM k a b ∈ S.image (fun u => k6OfacM k e u) := himg ▸ mem_univ _
  obtain ⟨u, huS, huCol⟩ := mem_image.1 hmem
  have hue : u ≠ e := ne_of_mem_erase huS
  have hU6 : ({a, b, c, d, e, f} : Finset (Fin 6)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem (by simp [hab, hac, had, hae, haf]),
        card_insert_of_notMem (by simp [hbc, hbd, hbe, hbf]),
        card_insert_of_notMem (by simp [hcd, hce, hcf]),
        card_insert_of_notMem (by simp [hde, hdf]),
        card_pair hef]
    simp
  have huU : u ∈ ({a, b, c, d, e, f} : Finset (Fin 6)) := hU6 ▸ mem_univ u
  simp only [mem_insert, mem_singleton] at huU
  rcases huU with hu | hu | hu | hu | hu | hu
  · rw [hu] at huCol
    exact absurd (k6OfacM_symm k e a ▸ huCol) (k6OfacM_proper k a e b hae hab hbe.symm)
  · rw [hu] at huCol
    exact absurd ((k6OfacM_symm k e b ▸ huCol).trans (k6OfacM_symm k a b))
      (k6OfacM_proper k b e a hbe hab.symm hae.symm)
  · rw [hu] at huCol
    exact absurd ((k6OfacM_symm k e c ▸ huCol).trans hEq) (k6OfacM_proper k c e d hce hcd hde.symm)
  · rw [hu] at huCol
    exact absurd ((k6OfacM_symm k e d ▸ huCol).trans (hEq.trans (k6OfacM_symm k c d)))
      (k6OfacM_proper k d e c hde hcd.symm hce.symm)
  · exact absurd hu hue
  · rw [hu] at huCol; exact huCol.symm

/-- In elke `F_k` vormt de vereniging van kleur `c0` en een andere kleur `c1 ≠ c0` een `C₆`
waarop 3 tegengestelde randparen een geldige 3-kleuring `{c0, c1, 5}` geven. -/
private def k6C6Check : Bool :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun k =>
  ([0, 1, 2, 3, 4] : List (Fin 5)).all fun c0 =>
  ([0, 1, 2, 3, 4] : List (Fin 5)).all fun c1 =>
    if c0 == c1 then true else
    -- Vind de 6-cyclus v0-v1-v2-v3-v4-v5-v0 met (v0,v1),(v2,v3),(v4,v5) kleur c0 en (v1,v2),(v3,v4),(v5,v0) kleur c1
    let v0 : Fin 6 := 0
    let findNbr (u : Fin 6) (c : Fin 5) : Fin 6 :=
      ([0, 1, 2, 3, 4, 5] : List (Fin 6)).find? (fun w => w != u && k6OfacM k u w == c) |>.getD 0
    let v1 := findNbr v0 c0
    let v2 := findNbr v1 c1
    let v3 := findNbr v2 c0
    let v4 := findNbr v3 c1
    let v5 := findNbr v4 c0
    let vs := [v0, v1, v2, v3, v4, v5]
    -- Alle 6 toppen distinct, randkleuren kloppen exact!
    vs.Nodup &&
    k6OfacM k v0 v1 == c0 && k6OfacM k v2 v3 == c0 && k6OfacM k v4 v5 == c0 &&
    k6OfacM k v1 v2 == c1 && k6OfacM k v3 v4 == c1 && k6OfacM k v5 v0 == c1

private theorem k6C6Check_ok : k6C6Check = true := by decide

private theorem k6OfacM_c6_witness (k : Fin 6) (c0 c1 : Fin 5) (hne : c0 ≠ c1) :
    ∃ v0 v1 v2 v3 v4 v5 : Fin 6,
      ([v0, v1, v2, v3, v4, v5] : List (Fin 6)).Nodup ∧
      k6OfacM k v0 v1 = c0 ∧ k6OfacM k v2 v3 = c0 ∧ k6OfacM k v4 v5 = c0 ∧
      k6OfacM k v1 v2 = c1 ∧ k6OfacM k v3 v4 = c1 ∧ k6OfacM k v5 v0 = c1 := by
  have hk : k ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases k <;> simp
  have hc0 : c0 ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases c0 <;> simp
  have hc1 : c1 ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by fin_cases c1 <;> simp
  have h1 := List.all_eq_true.1 k6C6Check_ok k hk
  have h2 := List.all_eq_true.1 h1 c0 hc0
  have h3 := List.all_eq_true.1 h2 c1 hc1
  simp only [beq_iff_eq, hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨_, _, _, _, _, _, h3.1.1.1.1.1.1, h3.1.1.1.1.1.2, h3.1.1.1.1.2,
    h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩

private theorem k6Ofac5_conf_card_eq_two {M N : Finset (Fin 6)}
    (hM2 : M.card = 2) (hN2 : N.card = 2) (hdisj : Disjoint M N) :
    ((univ : Finset (Fin 6)).filter (fun k => k6Ofac5 k M = k6Ofac5 k N)).card = 2 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hM2
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 hN2
  have hac : a ≠ c := fun h => disjoint_left.1 hdisj (mem_insert_self a {b}) (by rw [h]; exact mem_insert_self c {d})
  have had : a ≠ d := fun h => disjoint_left.1 hdisj (mem_insert_self a {b}) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self d))
  have hbc : b ≠ c := fun h => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self b)) (by rw [h]; exact mem_insert_self c {d})
  have hbd : b ≠ d := fun h => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self b)) (by rw [h]; exact mem_insert_of_mem (mem_singleton_self d))
  have hmem : ∀ x : Fin 6, x ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by decide
  have hnd : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup := by decide
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    k6ConfTwoBool_ok a (hmem a)) b (hmem b)) c (hmem c)) d (hmem d)
  have hcond : (a != b && a != c && a != d && b != c && b != d && c != d) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
  simp only [hcond, ↓reduceIte, beq_iff_eq] at h2
  have hfilt : (univ : Finset (Fin 6)).filter (fun k => k6Ofac5 k {a, b} = k6Ofac5 k {c, d}) =
      (([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun k => k6OfacM k a b == k6OfacM k c d)).toFinset := by
    ext k
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      beq_iff_eq, k6Ofac5_pair k hab, k6Ofac5_pair k hcd]
    exact ⟨fun h => ⟨hmem k, h⟩, fun h => h.2⟩
  rw [hfilt, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]
  exact h2

/-- Geval `K₆` (`∀ M ∈ S, M.card = 2`) met `anc : Finset (Fin 6) → Option (Fin 5)` (`r ≤ 3`).
Duivenhok over 6 eenfactorisaties (`≤ 5 × 2 = 10 < 12`) geeft een `F_k` met hoogstens één
conflicterend anker `a*`; bij `r(a*) = 2` schuift één rand naar kleur `5`, bij `r(a*) = 3`
geeft de 4-randen-`C₆`-wissel een conflictvrije 6-kleuring. -/
theorem k6_r3_six_colorable {S : Finset (Finset (Fin 6))}
    (hall2 : ∀ M ∈ S, M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ a, anc M = some a → anc N = some a → Disjoint M N) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ a, anc M = some a ∧ anc N = some a) → c M ≠ c N := by
  classical
  let Bad (k : Fin 6) : Finset (Fin 5) :=
    univ.filter (fun a => ∃ M ∈ S, ∃ N ∈ S, M ≠ N ∧ anc M = some a ∧ anc N = some a ∧
      k6Ofac5 k M = k6Ofac5 k N)
  -- Elk anker a ∈ Fin 5 heeft hoogstens 2 slechte eenfactorisaties k ∈ Fin 6!
  have hper_a : ∀ a : Fin 5, ((univ : Finset (Fin 6)).filter (fun k => a ∈ Bad k)).card ≤ 2 := by
    intro a
    by_cases h2 : ∃ M₁ ∈ S, ∃ M₂ ∈ S, M₁ ≠ M₂ ∧ anc M₁ = some a ∧ anc M₂ = some a
    · obtain ⟨M₁, hM₁S, M₂, hM₂S, hne12, ha1, ha2⟩ := h2
      have hd12 : Disjoint M₁ M₂ := hdisj M₁ hM₁S M₂ hM₂S hne12 a ha1 ha2
      have hsub : (univ : Finset (Fin 6)).filter (fun k => a ∈ Bad k) ⊆
          (univ : Finset (Fin 6)).filter (fun k => k6Ofac5 k M₁ = k6Ofac5 k M₂) := by
        intro k hk
        obtain ⟨-, M, hMS, N, hNS, hneMN, haM, haN, hcol⟩ := mem_filter.1 (mem_filter.1 hk).2
        refine mem_filter.2 ⟨mem_univ k, ?_⟩
        -- Alle lijnen met anker a zijn disjuncte 2-verzamelingen, dus hoogstens 3 in totaal!
        by_cases hM12 : (M = M₁ ∧ N = M₂) ∨ (M = M₂ ∧ N = M₁)
        · rcases hM12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcol
          · exact hcol.symm
        · -- Anders zijn er 3 disjuncte 2-verzamelingen {M₁, M₂, M₃} die Fin 6 partitiëren!
          -- {M, N} zijn twee ervan, en door k6OfacM_third hebben alle drie dezelfde kleur in F_k!
          have hpair3 : ∀ P Q R : Finset (Fin 6), P.card = 2 → Q.card = 2 → R.card = 2 →
              Disjoint P Q → Disjoint P R → Disjoint Q R →
              k6Ofac5 k P = k6Ofac5 k Q → k6Ofac5 k P = k6Ofac5 k R := by
            intro P Q R hP2 hQ2 hR2 dPQ dPR dQR hcPQ
            obtain ⟨x1, x2, h12, rfl⟩ := card_eq_two.1 hP2
            obtain ⟨y1, y2, h34, rfl⟩ := card_eq_two.1 hQ2
            obtain ⟨z1, z2, h56, rfl⟩ := card_eq_two.1 hR2
            rw [k6Ofac5_pair k h12, k6Ofac5_pair k h34] at hcPQ
            rw [k6Ofac5_pair k h12, k6Ofac5_pair k h56]
            have ne_of : ∀ {u v : Fin 6} {A B : Finset (Fin 6)}, Disjoint A B → u ∈ A → v ∈ B → u ≠ v :=
              fun d hu hv h => disjoint_left.1 d hu (h ▸ hv)
            exact k6OfacM_third k x1 x2 y1 y2 z1 z2 h12
              (ne_of dPQ (by simp) (by simp)) (ne_of dPQ (by simp) (by simp))
              (ne_of dPR (by simp) (by simp)) (ne_of dPR (by simp) (by simp))
              (ne_of dPQ (by simp) (by simp)) (ne_of dPQ (by simp) (by simp))
              (ne_of dPR (by simp) (by simp)) (ne_of dPR (by simp) (by simp))
              h34 (ne_of dQR (by simp) (by simp)) (ne_of dQR (by simp) (by simp))
              (ne_of dQR (by simp) (by simp)) (ne_of dQR (by simp) (by simp)) h56 hcPQ
          by_cases hM1 : M = M₁
          · subst hM1
            have hNM2 : N ≠ M₂ := fun h => hM12 (Or.inl ⟨rfl, h⟩)
            exact hpair3 M N M₂ (hall2 M hMS) (hall2 N hNS) (hall2 M₂ hM₂S)
              (hdisj M hMS N hNS hneMN a haM haN) hd12 (hdisj N hNS M₂ hM₂S hNM2 a haN ha2) hcol
          · by_cases hM2 : M = M₂
            · subst hM2
              have hNM1 : N ≠ M₁ := fun h => hM12 (Or.inr ⟨rfl, h⟩)
              exact (hpair3 M N M₁ (hall2 M hMS) (hall2 N hNS) (hall2 M₁ hM₁S)
                (hdisj M hMS N hNS hneMN a haM haN) hd12.symm (hdisj N hNS M₁ hM₁S hNM1 a haN ha1) hcol).symm
            · -- M ≠ M₁ en M ≠ M₂, dus {M₁, M₂, M} partitiëren Fin 6; N moet M₁ of M₂ zijn!
              have hN12 : N = M₁ ∨ N = M₂ := by
                by_contra hnot
                push Not at hnot
                have hU : (M₁ ∪ M₂ ∪ M ∪ N).card ≤ 6 := (card_le_univ _).trans (by simp)
                have hd1M := hdisj M₁ hM₁S M hMS (Ne.symm hM1) a ha1 haM
                have hd2M := hdisj M₂ hM₂S M hMS (Ne.symm hM2) a ha2 haM
                have hd1N := hdisj M₁ hM₁S N hNS (Ne.symm hnot.1) a ha1 haN
                have hd2N := hdisj M₂ hM₂S N hNS (Ne.symm hnot.2) a ha2 haN
                have hdMN := hdisj M hMS N hNS hneMN a haM haN
                rw [card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hd1N, hd2N⟩, hdMN⟩),
                    card_union_of_disjoint (disjoint_union_left.2 ⟨hd1M, hd2M⟩),
                    card_union_of_disjoint hd12, hall2 M₁ hM₁S, hall2 M₂ hM₂S, hall2 M hMS, hall2 N hNS] at hU
                omega
              rcases hN12 with rfl | rfl
              · exact (hpair3 N M M₂ (hall2 N hNS) (hall2 M hMS) (hall2 M₂ hM₂S)
                  (hdisj N hNS M hMS hneMN.symm a haN haM) hd12
                  (hdisj M hMS M₂ hM₂S hM2 a haM ha2) hcol.symm)
              · exact (hpair3 N M M₁ (hall2 N hNS) (hall2 M hMS) (hall2 M₁ hM₁S)
                  (hdisj N hNS M hMS hneMN.symm a haN haM) hd12.symm
                  (hdisj M hMS M₁ hM₁S hM1 a haM ha1) hcol.symm).symm
      exact (card_le_card hsub).trans (by rw [k6Ofac5_conf_card_eq_two (hall2 M₁ hM₁S) (hall2 M₂ hM₂S) hd12])
    · have hemp : (univ : Finset (Fin 6)).filter (fun k => a ∈ Bad k) = ∅ := by
        ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Bad]
        rintro ⟨M, hMS, N, hNS, hne, haM, haN, -⟩
        exact h2 ⟨M, hMS, N, hNS, hne, haM, haN⟩
      rw [hemp]; simp
  -- Dubbeltelling: ∑_{k : Fin 6} (Bad k).card = ∑_{a : Fin 5} #{k : a ∈ Bad k} ≤ 5 * 2 = 10 < 12!
  have hsum : ∑ k : Fin 6, (Bad k).card ≤ 10 := by
    have hdc : ∑ k : Fin 6, (Bad k).card =
        ∑ a : Fin 5, ((univ : Finset (Fin 6)).filter (fun k => a ∈ Bad k)).card := by
      simp only [card_eq_sum_ones]
      trans (∑ k : Fin 6, ∑ a : Fin 5, if a ∈ Bad k then 1 else 0)
      · refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      · rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter]
    rw [hdc]
    calc ∑ a : Fin 5, ((univ : Finset (Fin 6)).filter (fun k => a ∈ Bad k)).card
        ≤ ∑ _a : Fin 5, 2 := sum_le_sum fun a _ => hper_a a
      _ = 10 := by simp
  -- Dus bestaat er een k : Fin 6 met (Bad k).card ≤ 1!
  have hexk : ∃ k : Fin 6, (Bad k).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : 12 ≤ ∑ k : Fin 6, (Bad k).card := by
      calc 12 = ∑ _k : Fin 6, 2 := by simp
        _ ≤ ∑ k : Fin 6, (Bad k).card := sum_le_sum fun k _ => hall k
    omega
  obtain ⟨k, hk1⟩ := hexk
  by_cases hemp : Bad k = ∅
  · -- 0 conflicterende ankers: k6Ofac5 k is al geldig in Fin 5 ⊆ Fin 6!
    refine ⟨fun M => (k6Ofac5 k M).castSucc, ?_⟩
    intro M hM N hN hne hconf hEq
    have hEq5 : k6Ofac5 k M = k6Ofac5 k N := Fin.castSucc_injective 5 hEq
    rcases hconf with hnd | ⟨a, haM, haN⟩
    · exact k6Ofac5_proper k (hall2 M hM) (hall2 N hN) hne hnd hEq5
    · have haB : a ∈ Bad k := mem_filter.2 ⟨mem_univ a, M, hM, N, hN, hne, haM, haN, hEq5⟩
      rw [hemp] at haB; exact notMem_empty a haB
  · -- Precies 1 conflicterend anker a* ∈ Bad k!
    obtain ⟨aStar, haStar⟩ := card_eq_one.1 (show (Bad k).card = 1 by
      have := card_pos.2 (nonempty_iff_ne_empty.2 hemp); omega)
    have hbad_eq : ∀ a, a ∈ Bad k → a = aStar := fun a ha => mem_singleton.1 (haStar ▸ ha)
    obtain ⟨-, M₀, hM₀S, N₀, hN₀S, hne0, haM₀, haN₀, hc0Eq⟩ :=
      mem_filter.1 (show aStar ∈ Bad k by rw [haStar]; exact mem_singleton_self aStar)
    set c0 : Fin 5 := k6Ofac5 k M₀
    -- Splits naar: heeft aStar hoogstens 2 lijnen in S, of precies 3 lijnen in S?
    by_cases h3 : ∃ P₀ ∈ S, P₀ ≠ M₀ ∧ P₀ ≠ N₀ ∧ anc P₀ = some aStar
    · -- Geval r(aStar) = 3: alle 3 randen van kleur c0 in F_k hebben anker aStar!
      -- Kies een andere kleur c1 ≠ c0 en pas de 4-randen-C₆-wissel toe!
      let c1 : Fin 5 := if c0 = 0 then 1 else 0
      have hc01 : c0 ≠ c1 := by
        simp only [c1]; split_ifs with h
        · rw [h]; decide
        · exact h
      obtain ⟨v0, v1, v2, v3, v4, v5, hndV, he1, he2, he3, hf1, hf2, hf3⟩ :=
        k6OfacM_c6_witness k c0 c1 hc01
      have hneV : ∀ {i j : Fin 6}, i ≠ j →
          ([v0, v1, v2, v3, v4, v5] : List (Fin 6))[i.val] ≠
          ([v0, v1, v2, v3, v4, v5] : List (Fin 6))[j.val] := by
        intro i j hij
        exact (List.Nodup.getElem_inj_iff hndV).ne.2 (Fin.val_ne_of_ne hij)
      have h01 : v0 ≠ v1 := hneV (i := 0) (j := 1) (by decide)
      have h12 : v1 ≠ v2 := hneV (i := 1) (j := 2) (by decide)
      have h23 : v2 ≠ v3 := hneV (i := 2) (j := 3) (by decide)
      have h34 : v3 ≠ v4 := hneV (i := 3) (j := 4) (by decide)
      have h45 : v4 ≠ v5 := hneV (i := 4) (j := 5) (by decide)
      have h50 : v5 ≠ v0 := hneV (i := 5) (j := 0) (by decide)
      have h02 : v0 ≠ v2 := hneV (i := 0) (j := 2) (by decide)
      have h03 : v0 ≠ v3 := hneV (i := 0) (j := 3) (by decide)
      have h04 : v0 ≠ v4 := hneV (i := 0) (j := 4) (by decide)
      have h13 : v1 ≠ v3 := hneV (i := 1) (j := 3) (by decide)
      have h14 : v1 ≠ v4 := hneV (i := 1) (j := 4) (by decide)
      have h15 : v1 ≠ v5 := hneV (i := 1) (j := 5) (by decide)
      have h24 : v2 ≠ v4 := hneV (i := 2) (j := 4) (by decide)
      have h25 : v2 ≠ v5 := hneV (i := 2) (j := 5) (by decide)
      have h35 : v3 ≠ v5 := hneV (i := 3) (j := 5) (by decide)
      -- Elke lijn van S met k6Ofac5 k M = c0 moet één van {v0,v1},{v2,v3},{v4,v5} zijn!
      have hc0_mem : ∀ M ∈ S, k6Ofac5 k M = c0 →
          M = ({v0, v1} : Finset (Fin 6)) ∨ M = {v2, v3} ∨ M = {v4, v5} := by
        intro M hMS hMc
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (hall2 M hMS)
        rw [k6Ofac5_pair k hxy] at hMc
        have hV6 : ({v0, v1, v2, v3, v4, v5} : Finset (Fin 6)) = univ := by
          apply eq_of_subset_of_card_le (subset_univ _)
          have hcard6 : ([v0, v1, v2, v3, v4, v5] : List (Fin 6)).toFinset.card = 6 := by
            rw [List.toFinset_card_of_nodup hndV]; rfl
          simpa [List.toFinset_cons] using hcard6.ge
        have hxV : x ∈ ({v0, v1, v2, v3, v4, v5} : Finset (Fin 6)) := hV6 ▸ mem_univ x
        have huniq : ∀ u w1 w2 : Fin 6, u ≠ w1 → u ≠ w2 →
            k6OfacM k u w1 = c0 → k6OfacM k u w2 = c0 → w1 = w2 := by
          intro u w1 w2 h1 h2 hc1 hc2
          by_contra hne'
          exact k6OfacM_proper k u w1 w2 h1 h2 hne' (hc1.trans hc2.symm)
        simp only [mem_insert, mem_singleton] at hxV
        rcases hxV with hx | hx | hx | hx | hx | hx
        · rw [hx] at hxy hMc ⊢; left; rw [huniq v0 y v1 hxy h01 hMc he1]
        · rw [hx] at hxy hMc ⊢; left; rw [huniq v1 y v0 hxy h01.symm hMc (k6OfacM_symm k v0 v1 ▸ he1), pair_comm]
        · rw [hx] at hxy hMc ⊢; right; left; rw [huniq v2 y v3 hxy h23 hMc he2]
        · rw [hx] at hxy hMc ⊢; right; left; rw [huniq v3 y v2 hxy h23.symm hMc (k6OfacM_symm k v2 v3 ▸ he2), pair_comm]
        · rw [hx] at hxy hMc ⊢; right; right; rw [huniq v4 y v5 hxy h45 hMc he3]
        · rw [hx] at hxy hMc ⊢; right; right; rw [huniq v5 y v4 hxy h45.symm hMc (k6OfacM_symm k v4 v5 ▸ he3), pair_comm]
      have hc1_mem : ∀ M ∈ S, k6Ofac5 k M = c1 →
          M = ({v1, v2} : Finset (Fin 6)) ∨ M = {v3, v4} ∨ M = {v5, v0} := by
        intro M hMS hMc
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (hall2 M hMS)
        rw [k6Ofac5_pair k hxy] at hMc
        have hV6 : ({v0, v1, v2, v3, v4, v5} : Finset (Fin 6)) = univ := by
          apply eq_of_subset_of_card_le (subset_univ _)
          have hcard6 : ([v0, v1, v2, v3, v4, v5] : List (Fin 6)).toFinset.card = 6 := by
            rw [List.toFinset_card_of_nodup hndV]; rfl
          simpa [List.toFinset_cons] using hcard6.ge
        have hxV : x ∈ ({v0, v1, v2, v3, v4, v5} : Finset (Fin 6)) := hV6 ▸ mem_univ x
        have huniq : ∀ u w1 w2 : Fin 6, u ≠ w1 → u ≠ w2 →
            k6OfacM k u w1 = c1 → k6OfacM k u w2 = c1 → w1 = w2 := by
          intro u w1 w2 h1 h2 hc1 hc2
          by_contra hne'
          exact k6OfacM_proper k u w1 w2 h1 h2 hne' (hc1.trans hc2.symm)
        simp only [mem_insert, mem_singleton] at hxV
        rcases hxV with hx | hx | hx | hx | hx | hx
        · rw [hx] at hxy hMc ⊢; right; right; rw [huniq v0 y v5 hxy h50.symm hMc (k6OfacM_symm k v5 v0 ▸ hf3), pair_comm]
        · rw [hx] at hxy hMc ⊢; left; rw [huniq v1 y v2 hxy h12 hMc hf1]
        · rw [hx] at hxy hMc ⊢; left; rw [huniq v2 y v1 hxy h12.symm hMc (k6OfacM_symm k v1 v2 ▸ hf1), pair_comm]
        · rw [hx] at hxy hMc ⊢; right; left; rw [huniq v3 y v4 hxy h34 hMc hf2]
        · rw [hx] at hxy hMc ⊢; right; left; rw [huniq v4 y v3 hxy h34.symm hMc (k6OfacM_symm k v3 v4 ▸ hf2), pair_comm]
        · rw [hx] at hxy hMc ⊢; right; right; rw [huniq v5 y v0 hxy h50 hMc hf3]
      -- Alle 3 lijnen {M₀, N₀, P₀} van aStar hebben kleur c0, dus vormen exact {{v0,v1},{v2,v3},{v4,v5}}!
      obtain ⟨P₀, hP₀S, hPM, hPN, haP₀⟩ := h3
      have hP₀c : k6Ofac5 k P₀ = c0 := by
        have hdMN := hdisj M₀ hM₀S N₀ hN₀S hne0 aStar haM₀ haN₀
        have hdMP := hdisj M₀ hM₀S P₀ hP₀S hPM.symm aStar haM₀ haP₀
        have hdNP := hdisj N₀ hN₀S P₀ hP₀S hPN.symm aStar haN₀ haP₀
        obtain ⟨x1, x2, h12', hM0eq⟩ := card_eq_two.1 (hall2 M₀ hM₀S)
        obtain ⟨y1, y2, h34', hN0eq⟩ := card_eq_two.1 (hall2 N₀ hN₀S)
        obtain ⟨z1, z2, h56', hP0eq⟩ := card_eq_two.1 (hall2 P₀ hP₀S)
        have ne_of : ∀ {u v : Fin 6} {A B : Finset (Fin 6)}, Disjoint A B → u ∈ A → v ∈ B → u ≠ v :=
          fun d hu hv h => disjoint_left.1 d hu (h ▸ hv)
        have hcEq' : k6OfacM k x1 x2 = k6OfacM k y1 y2 := by
          simpa [c0, hM0eq, hN0eq, k6Ofac5_pair k h12', k6Ofac5_pair k h34'] using hc0Eq
        have hc3 : k6OfacM k x1 x2 = k6OfacM k z1 z2 := by
          rw [hM0eq, hN0eq] at hdMN; rw [hM0eq, hP0eq] at hdMP; rw [hN0eq, hP0eq] at hdNP
          exact k6OfacM_third k x1 x2 y1 y2 z1 z2 h12'
            (ne_of hdMN (by simp) (by simp)) (ne_of hdMN (by simp) (by simp))
            (ne_of hdMP (by simp) (by simp)) (ne_of hdMP (by simp) (by simp))
            (ne_of hdMN (by simp) (by simp)) (ne_of hdMN (by simp) (by simp))
            (ne_of hdMP (by simp) (by simp)) (ne_of hdMP (by simp) (by simp))
            h34' (ne_of hdNP (by simp) (by simp)) (ne_of hdNP (by simp) (by simp))
            (ne_of hdNP (by simp) (by simp)) (ne_of hdNP (by simp) (by simp)) h56' hcEq'
        simpa [c0, hM0eq, hP0eq, k6Ofac5_pair k h12', k6Ofac5_pair k h56'] using hc3.symm
      have hcov_aStar : M₀ ∪ N₀ ∪ P₀ = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        have hdMN := hdisj M₀ hM₀S N₀ hN₀S hne0 aStar haM₀ haN₀
        have hdMP := hdisj M₀ hM₀S P₀ hP₀S hPM.symm aStar haM₀ haP₀
        have hdNP := hdisj N₀ hN₀S P₀ hP₀S hPN.symm aStar haN₀ haP₀
        rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hdMP, hdNP⟩),
            card_union_of_disjoint hdMN, hall2 M₀ hM₀S, hall2 N₀ hN₀S, hall2 P₀ hP₀S]
        simp
      -- Elke lijn in {e1, e2, e3} die in S ligt heeft anker aStar, en elke andere lijn in S NIET!
      have haStar_of_c0 : ∀ M ∈ S, k6Ofac5 k M = c0 → anc M = some aStar := by
        intro M hMS hMc
        have hM3 : M = M₀ ∨ M = N₀ ∨ M = P₀ := by
          have h1 := hc0_mem M₀ hM₀S rfl
          have h2 := hc0_mem N₀ hN₀S hc0Eq.symm
          have h3' := hc0_mem P₀ hP₀S hP₀c
          have h4 := hc0_mem M hMS hMc
          have hsub : ({M₀, N₀, P₀} : Finset (Finset (Fin 6))) ⊆ {{v0, v1}, {v2, v3}, {v4, v5}} := by
            intro X hX; simp only [mem_insert, mem_singleton] at hX ⊢
            rcases hX with rfl | rfl | rfl <;> assumption
          have heq : ({M₀, N₀, P₀} : Finset (Finset (Fin 6))) = {{v0, v1}, {v2, v3}, {v4, v5}} := by
            apply eq_of_subset_of_card_le hsub
            have hcardR : ({M₀, N₀, P₀} : Finset (Finset (Fin 6))).card = 3 := by
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne0, hPM.symm⟩),
                  card_pair hPN.symm]
            have hcardL : ({{v0, v1}, {v2, v3}, {v4, v5}} : Finset (Finset (Fin 6))).card ≤ 3 :=
              (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
            omega
          have hMm : M ∈ ({M₀, N₀, P₀} : Finset (Finset (Fin 6))) := by rw [heq]; simp [h4]
          simpa using hMm
        rcases hM3 with rfl | rfl | rfl
        · exact haM₀
        · exact haN₀
        · exact haP₀
      have hnot_aStar : ∀ M ∈ S, k6Ofac5 k M ≠ c0 → anc M ≠ some aStar := by
        intro M hMS hMc
        have hne1 : M ≠ M₀ := fun h => hMc (h ▸ rfl)
        have hne2 : M ≠ N₀ := fun h => hMc (h ▸ hc0Eq.symm)
        have hne3 : M ≠ P₀ := fun h => hMc (h ▸ hP₀c)
        exact anc_ne_of_cover6 anc hdisj hM₀S hN₀S hP₀S hMS haM₀ haN₀ haP₀ hcov_aStar
          (card_pos.1 (by rw [hall2 M hMS]; omega)) hne1 hne2 hne3
      -- De 4-randen-C₆-herkleuring!
      let e1 : Finset (Fin 6) := {v0, v1}
      let e2 : Finset (Fin 6) := {v2, v3}
      let e3 : Finset (Fin 6) := {v4, v5}
      let f1 : Finset (Fin 6) := {v1, v2}
      let f2 : Finset (Fin 6) := {v3, v4}
      let f3 : Finset (Fin 6) := {v5, v0}
      let col : Finset (Fin 6) → Fin 6 := fun M =>
        if M = e1 ∨ M = f2 then 5
        else if M = f1 then c0.castSucc
        else if M = e2 then c1.castSucc
        else (k6Ofac5 k M).castSucc
      have he1c : k6Ofac5 k e1 = c0 := by simpa [e1, k6Ofac5_pair k h01] using he1
      have he2c : k6Ofac5 k e2 = c0 := by simpa [e2, k6Ofac5_pair k h23] using he2
      have he3c : k6Ofac5 k e3 = c0 := by simpa [e3, k6Ofac5_pair k h45] using he3
      have hf1c : k6Ofac5 k f1 = c1 := by simpa [f1, k6Ofac5_pair k h12] using hf1
      have hf2c : k6Ofac5 k f2 = c1 := by simpa [f2, k6Ofac5_pair k h34] using hf2
      have hf3c : k6Ofac5 k f3 = c1 := by simpa [f3, k6Ofac5_pair k h50] using hf3
      have hdisj_pair : ∀ {x1 x2 y1 y2 : Fin 6}, x1 ≠ y1 → x1 ≠ y2 → x2 ≠ y1 → x2 ≠ y2 →
          Disjoint ({x1, x2} : Finset (Fin 6)) {y1, y2} := by
        intro x1 x2 y1 y2 a b c d
        rw [disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> simp_all
      have hne5 : ∀ x : Fin 5, x.castSucc ≠ (5 : Fin 6) := fun x h => by
        have := congrArg Fin.val h; simp at this; omega
      have hcol_char5 : ∀ M ∈ S, col M = 5 ↔ M = e1 ∨ M = f2 := by
        intro M _; unfold col
        by_cases h : M = e1 ∨ M = f2
        · simp [h]
        · simp only [h, ↓reduceIte, iff_false]
          split_ifs <;> exact hne5 _
      have hpair_ne : ∀ {x1 x2 y1 y2 : Fin 6}, x1 ≠ y1 → x1 ≠ y2 →
          ({x1, x2} : Finset (Fin 6)) ≠ {y1, y2} := by
        intro x1 x2 y1 y2 h1 h2 heq
        have hm : x1 ∈ ({y1, y2} : Finset (Fin 6)) := heq ▸ mem_insert_self x1 {x2}
        simp only [mem_insert, mem_singleton] at hm
        exact hm.elim h1 h2
      have hpair_ne2 : ∀ {x1 x2 y1 y2 : Fin 6}, x2 ≠ y1 → x2 ≠ y2 →
          ({x1, x2} : Finset (Fin 6)) ≠ {y1, y2} := by
        intro x1 x2 y1 y2 h1 h2 heq
        have hm : x2 ∈ ({y1, y2} : Finset (Fin 6)) := heq ▸ mem_insert_of_mem (mem_singleton_self x2)
        simp only [mem_insert, mem_singleton] at hm
        exact hm.elim h1 h2
      have hcol_char0 : ∀ M ∈ S, col M = c0.castSucc ↔ M = f1 ∨ M = e3 := by
        intro M hMS; unfold col
        have hc01' : c0.castSucc ≠ c1.castSucc := fun h => hc01 (Fin.castSucc_injective 5 h)
        by_cases h5' : M = e1 ∨ M = f2
        · simp only [h5', ↓reduceIte]
          constructor
          · intro h; exact absurd h.symm (hne5 c0)
          · rintro (rfl | rfl)
            · rcases h5' with h | h
              · exact absurd h.symm (hpair_ne h01 h02)
              · exact absurd h (hpair_ne h13 h14)
            · rcases h5' with h | h
              · exact absurd h (hpair_ne h04.symm h14.symm)
              · exact absurd h (hpair_ne2 h35.symm h45.symm)
        · push Not at h5'
          simp only [h5'.1, h5'.2, or_self, ↓reduceIte]
          by_cases hf1' : M = f1
          · simp [hf1']
          · simp only [hf1', ↓reduceIte, false_or]
            by_cases he2' : M = e2
            · simp only [he2', ↓reduceIte]
              constructor
              · intro h; exact absurd h.symm hc01'
              · intro h; exact absurd h (hpair_ne h24 h25)
            · simp only [he2', ↓reduceIte]
              constructor
              · intro h
                have := hc0_mem M hMS (Fin.castSucc_injective 5 h)
                rcases this with rfl | rfl | rfl
                · exact absurd rfl h5'.1
                · exact absurd rfl he2'
                · rfl
              · rintro rfl; exact congrArg Fin.castSucc he3c
      have hcol_char1 : ∀ M ∈ S, col M = c1.castSucc ↔ M = e2 ∨ M = f3 := by
        intro M hMS; unfold col
        have hc01' : c0.castSucc ≠ c1.castSucc := fun h => hc01 (Fin.castSucc_injective 5 h)
        by_cases h5' : M = e1 ∨ M = f2
        · simp only [h5', ↓reduceIte]
          constructor
          · intro h; exact absurd h.symm (hne5 c1)
          · rintro (rfl | rfl)
            · rcases h5' with h | h
              · exact absurd h (hpair_ne h02.symm h12.symm)
              · exact absurd h (hpair_ne h23 h24)
            · rcases h5' with h | h
              · exact absurd h (hpair_ne h50 h15.symm)
              · exact absurd h (hpair_ne h35.symm h45.symm)
        · push Not at h5'
          simp only [h5'.1, h5'.2, or_self, ↓reduceIte]
          by_cases hf1' : M = f1
          · simp only [hf1', ↓reduceIte]
            constructor
            · intro h; exact absurd h hc01'
            · rintro (h | h)
              · exact absurd h (hpair_ne h12 h13)
              · exact absurd h (hpair_ne h15 h01.symm)
          · simp only [hf1', ↓reduceIte]
            by_cases he2' : M = e2
            · simp [he2']
            · simp only [he2', ↓reduceIte, false_or]
              constructor
              · intro h
                have := hc1_mem M hMS (Fin.castSucc_injective 5 h)
                rcases this with rfl | rfl | rfl
                · exact absurd rfl hf1'
                · exact absurd rfl h5'.2
                · rfl
              · rintro rfl; exact congrArg Fin.castSucc hf3c
      refine ⟨col, ?_⟩
      intro M hMS N hNS hne hconf hEq
      have hpair_ok : ∀ (A B : Finset (Fin 6)), A ∈ S → B ∈ S →
          Disjoint A B → k6Ofac5 k A = c0 → k6Ofac5 k B ≠ c0 →
          ((M = A ∧ N = B) ∨ (M = B ∧ N = A)) → False := by
        intro A B hAS hBS hAB hAc hBc hMN
        have haA : anc A = some aStar := haStar_of_c0 A hAS hAc
        have haB : anc B ≠ some aStar := hnot_aStar B hBS hBc
        rcases hMN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hconf with hnd | ⟨a, h1, h2⟩
          · exact hnd hAB
          · rw [haA] at h1; exact haB (Option.some.inj h1 ▸ h2)
        · rcases hconf with hnd | ⟨a, h1, h2⟩
          · exact hnd hAB.symm
          · rw [haA] at h2; exact haB (Option.some.inj h2 ▸ h1)
      by_cases h5M : col M = 5
      · have h5N : col N = 5 := hEq ▸ h5M
        rcases (hcol_char5 M hMS).1 h5M with rfl | rfl <;>
        rcases (hcol_char5 N hNS).1 h5N with rfl | rfl
        · exact hne rfl
        · exact hpair_ok e1 f2 hMS hNS (hdisj_pair h03 h04 h13 h14) he1c (hf2c ▸ hc01.symm) (Or.inl ⟨rfl, rfl⟩)
        · exact hpair_ok e1 f2 hNS hMS (hdisj_pair h03 h04 h13 h14) he1c (hf2c ▸ hc01.symm) (Or.inr ⟨rfl, rfl⟩)
        · exact hne rfl
      by_cases h0M : col M = c0.castSucc
      · have h0N : col N = c0.castSucc := hEq ▸ h0M
        rcases (hcol_char0 M hMS).1 h0M with rfl | rfl <;>
        rcases (hcol_char0 N hNS).1 h0N with rfl | rfl
        · exact hne rfl
        · exact hpair_ok e3 f1 hNS hMS (hdisj_pair h14.symm h24.symm h15.symm h25.symm) he3c (hf1c ▸ hc01.symm) (Or.inr ⟨rfl, rfl⟩)
        · exact hpair_ok e3 f1 hMS hNS (hdisj_pair h14.symm h24.symm h15.symm h25.symm) he3c (hf1c ▸ hc01.symm) (Or.inl ⟨rfl, rfl⟩)
        · exact hne rfl
      by_cases h1M : col M = c1.castSucc
      · have h1N : col N = c1.castSucc := hEq ▸ h1M
        rcases (hcol_char1 M hMS).1 h1M with rfl | rfl <;>
        rcases (hcol_char1 N hNS).1 h1N with rfl | rfl
        · exact hne rfl
        · exact hpair_ok e2 f3 hMS hNS (hdisj_pair h25 h02.symm h35 h03.symm) he2c (hf3c ▸ hc01.symm) (Or.inl ⟨rfl, rfl⟩)
        · exact hpair_ok e2 f3 hNS hMS (hdisj_pair h25 h02.symm h35 h03.symm) he2c (hf3c ▸ hc01.symm) (Or.inr ⟨rfl, rfl⟩)
        · exact hne rfl
      -- Anders: zowel M als N behouden hun oorspronkelijke kleur ≠ c0, c1!
      have h5N : col N ≠ 5 := fun h => h5M (hEq.trans h)
      have h0N : col N ≠ c0.castSucc := fun h => h0M (hEq.trans h)
      have h1N : col N ≠ c1.castSucc := fun h => h1M (hEq.trans h)
      have hMeq : col M = (k6Ofac5 k M).castSucc := by
        have hM5 : ¬ (M = e1 ∨ M = f2) := fun h => h5M ((hcol_char5 M hMS).2 h)
        have hMf1 : M ≠ f1 := fun h => h0M ((hcol_char0 M hMS).2 (Or.inl h))
        have hMe2 : M ≠ e2 := fun h => h1M ((hcol_char1 M hMS).2 (Or.inl h))
        simp only [col, hM5, hMf1, hMe2, ↓reduceIte]
      have hNeq : col N = (k6Ofac5 k N).castSucc := by
        have hN5 : ¬ (N = e1 ∨ N = f2) := fun h => h5N ((hcol_char5 N hNS).2 h)
        have hNf1 : N ≠ f1 := fun h => h0N ((hcol_char0 N hNS).2 (Or.inl h))
        have hNe2 : N ≠ e2 := fun h => h1N ((hcol_char1 N hNS).2 (Or.inl h))
        simp only [col, hN5, hNf1, hNe2, ↓reduceIte]
      have hEq5 : k6Ofac5 k M = k6Ofac5 k N := Fin.castSucc_injective 5 (hMeq.symm.trans (hEq.trans hNeq))
      rcases hconf with hnd | ⟨a, haM, haN⟩
      · exact k6Ofac5_proper k (hall2 M hMS) (hall2 N hNS) hne hnd hEq5
      · have haEq : a = aStar := hbad_eq a (mem_filter.2 ⟨mem_univ a, M, hMS, N, hNS, hne, haM, haN, hEq5⟩)
        subst haEq
        have hMc0 : k6Ofac5 k M ≠ c0 := fun h => h0M (hMeq.trans (congrArg Fin.castSucc h))
        exact hnot_aStar M hMS hMc0 haM
    · -- Geval r(aStar) = 2: verplaats eenvoudig M₀ naar kleur 5!
      push Not at h3
      let col : Finset (Fin 6) → Fin 6 := fun M => if M = M₀ then 5 else (k6Ofac5 k M).castSucc
      have hne5 : ∀ x : Fin 5, x.castSucc ≠ (5 : Fin 6) := fun x h => by
        have := congrArg Fin.val h; simp at this; omega
      refine ⟨col, ?_⟩
      intro M hMS N hNS hne hconf hEq
      by_cases hM : M = M₀ <;> by_cases hN : N = M₀
      · exact hne (hM.trans hN.symm)
      · simp only [col, hM, hN, ↓reduceIte] at hEq
        exact hne5 _ hEq.symm
      · simp only [col, hM, hN, ↓reduceIte] at hEq
        exact hne5 _ hEq
      · simp only [col, hM, hN, ↓reduceIte] at hEq
        have hEq5 : k6Ofac5 k M = k6Ofac5 k N := Fin.castSucc_injective 5 hEq
        rcases hconf with hnd | ⟨a, haM, haN⟩
        · exact k6Ofac5_proper k (hall2 M hMS) (hall2 N hNS) hne hnd hEq5
        · have haEq : a = aStar := hbad_eq a (mem_filter.2 ⟨mem_univ a, M, hMS, N, hNS, hne, haM, haN, hEq5⟩)
          subst haEq
          by_cases hMN0 : M = N₀
          · exact h3 N hNS hN (hMN0 ▸ hne.symm) haN
          · exact h3 M hMS hM hMN0 haM

/-! ## 4. De vijf `r = 3`-gevallen met 3-lijnen (genormaliseerd met `k₀`) -/

/-! ### 4a. Twee disjuncte 3-lijnen (`T = {0,1,2}`, `Z = {3,4,5}`, `k₀ = {{0,3},{1,4},{2,5}}`) -/

private def sp2dLines : List (Finset (Fin 6)) :=
  [{0, 1, 2}, {3, 4, 5}, {0, 3}, {1, 4}, {2, 5},
   {0, 4}, {1, 5}, {2, 3}, {0, 5}, {1, 3}, {2, 4}]

private def sp2dCols (idx : Fin 5) (i : Fin sp2dLines.length) : Fin 6 :=
  match idx with
  | 0 => ([4, 5, 0, 2, 1,  1, 0, 2, 2, 1, 0] : List (Fin 6)).getD i.val 0 -- base O
  | 1 => ([4, 5, 0, 2, 1,  3, 3, 3, 2, 1, 0] : List (Fin 6)).getD i.val 0 -- E1 -> 3
  | 2 => ([4, 5, 0, 2, 1,  3, 0, 2, 2, 1, 0] : List (Fin 6)).getD i.val 0 -- 5({0,4}) -> 3
  | 3 => ([4, 5, 0, 2, 1,  1, 3, 2, 2, 1, 0] : List (Fin 6)).getD i.val 0 -- 6({1,5}) -> 3
  | 4 => ([4, 5, 0, 2, 1,  1, 0, 3, 2, 1, 0] : List (Fin 6)).getD i.val 0 -- 7({2,3}) -> 3

private def sp2dMask (i : Fin sp2dLines.length) : Nat :=
  ([7, 56, 9, 18, 36, 17, 34, 12, 33, 10, 20] : List Nat).getD i.val 0

private theorem sp2dMask_mem :
    ∀ i : Fin sp2dLines.length, ∀ x : Fin 6,
      x ∈ sp2dLines.get i ↔ ((sp2dMask i >>> x.val) &&& 1 = 1) := by decide

private theorem sp2dCols_disj_mask :
    ∀ idx : Fin 5, ∀ i j : Fin sp2dLines.length, i ≠ j → sp2dCols idx i = sp2dCols idx j →
      (sp2dMask i &&& sp2dMask j) = 0 := by
  intro idx; fin_cases idx <;> decide

private theorem sp2dCols_disj :
    ∀ idx : Fin 5, ∀ i j : Fin sp2dLines.length, i ≠ j → sp2dCols idx i = sp2dCols idx j →
      Disjoint (sp2dLines.get i) (sp2dLines.get j) := by
  intro idx i j hij hc
  rw [disjoint_left]; intro x hxi hxj
  exact bit_and_zero_of_and_zero (sp2dCols_disj_mask idx i j hij hc)
    ((sp2dMask_mem i x).1 hxi) ((sp2dMask_mem j x).1 hxj)

private theorem sp2d_ne_234 :
    ∀ j : Fin sp2dLines.length, j.val ≠ 2 → j.val ≠ 3 → j.val ≠ 4 →
      sp2dLines.get j ≠ {0, 3} ∧ sp2dLines.get j ≠ {1, 4} ∧ sp2dLines.get j ≠ {2, 5} := by decide

private theorem sp2dCols_same (idx : Fin 5) :
    ∀ i j : Fin sp2dLines.length, i.val < j.val → sp2dCols idx i = sp2dCols idx j →
      i.val ∈ ({2, 3, 4} : Finset ℕ) ∨
      match idx with
      | 0 => (i.val = 5 ∧ j.val = 9) ∨ (i.val = 6 ∧ j.val = 10) ∨ (i.val = 7 ∧ j.val = 8)
      | 1 => (i.val = 5 ∧ j.val = 6) ∨ (i.val = 5 ∧ j.val = 7) ∨ (i.val = 6 ∧ j.val = 7)
      | 2 => (i.val = 6 ∧ j.val = 10) ∨ (i.val = 7 ∧ j.val = 8)
      | 3 => (i.val = 5 ∧ j.val = 9) ∨ (i.val = 7 ∧ j.val = 8)
      | 4 => (i.val = 5 ∧ j.val = 9) ∨ (i.val = 6 ∧ j.val = 10) := by
  fin_cases idx <;> decide

private theorem sp2d_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({3, 4, 5} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) ∈ sp2dLines := by decide

theorem sp6_two_disj_triples_r3_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2} : Finset (Fin 6)) ∈ S) (hZ : ({3, 4, 5} : Finset (Fin 6)) ∈ S)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {k₀ : Fin 5}
    (h03 : ({0, 3} : Finset (Fin 6)) ∈ S) (h14 : ({1, 4} : Finset (Fin 6)) ∈ S)
    (h25 : ({2, 5} : Finset (Fin 6)) ∈ S)
    (ha03 : anc {0, 3} = some k₀) (ha14 : anc {1, 4} = some k₀) (ha25 : anc {2, 5} = some k₀) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp2dLines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    by_cases h2 : M = {3, 4, 5}; · rw [h2]; decide
    have hM2 : M.card = 2 := by
      have hm1 : (M ∩ {0, 1, 2}).card ≤ 1 := hS.linear M hM {0, 1, 2} hT h1
      have hm2 : (M ∩ {3, 4, 5}).card ≤ 1 := hS.linear M hM {3, 4, 5} hZ h2
      have hU : M = (M ∩ {0, 1, 2}) ∪ (M ∩ {3, 4, 5}) := by
        ext x; simp only [mem_union, mem_inter]; constructor
        · intro hx
          have hmem6 : x ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ x ∈ ({3, 4, 5} : Finset (Fin 6)) := by
            fin_cases x <;> decide
          rcases hmem6 with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hge := hS.size_ge M hM
      have hle : M.card ≤ (M ∩ {0, 1, 2}).card + (M ∩ {3, 4, 5}).card := by
        conv_lhs => rw [hU]
        exact card_union_le _ _
      omega
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hM2
    have hnot : ∀ A ∈ S, ({u, v} : Finset (Fin 6)) ≠ A → ¬ ({u, v} ⊆ A) := fun A hAS hne hsub =>
      hne (ls6_eq hS hM hAS huv (by simp) (by simp) (hsub (by simp)) (hsub (by simp)))
    exact sp2d_pair_outside u v huv (hnot _ hT h1) (hnot _ hZ h2)
  have hcov : ({0, 3} : Finset (Fin 6)) ∪ {1, 4} ∪ {2, 5} = univ := by decide
  have hno_k0_pair : ∀ (i j : Fin sp2dLines.length), i.val < j.val →
      i.val ∈ ({2, 3, 4} : Finset ℕ) → sp2dLines.get j ∈ S →
      j.val ∉ ({2, 3, 4} : Finset ℕ) →
      ∀ k, ¬ (anc (sp2dLines.get i) = some k ∧ anc (sp2dLines.get j) = some k) := by
    intro i j _ hi hjS hjnot k ⟨h1, h2⟩
    have hi_k0 : anc (sp2dLines.get i) = some k₀ := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with h | h | h <;> rcases i with ⟨_, _⟩ <;> subst h
      · exact ha03
      · exact ha14
      · exact ha25
    have hk : k = k₀ := Option.some.inj (h1.symm.trans hi_k0)
    subst hk
    have hjne : sp2dLines.get j ≠ {0, 3} ∧ sp2dLines.get j ≠ {1, 4} ∧ sp2dLines.get j ≠ {2, 5} := by
      simp only [mem_insert, mem_singleton, not_or] at hjnot
      exact sp2d_ne_234 j hjnot.1 hjnot.2.1 hjnot.2.2
    exact anc_ne_of_cover6 anc hdisj h03 h14 h25 hjS ha03 ha14 ha25 hcov
      (card_pos.1 (by have := hS.size_ge _ hjS; omega)) hjne.1 hjne.2.1 hjne.2.2 h2
  have hcol_ne_234 : ∀ idx : Fin 5, ∀ i j : Fin sp2dLines.length, i.val < j.val →
      i.val ∈ ({2, 3, 4} : Finset ℕ) → sp2dCols idx i = sp2dCols idx j →
      j.val ∉ ({2, 3, 4} : Finset ℕ) := by
    intro idx; fin_cases idx <;> decide
  let same (A B : Finset (Fin 6)) : Prop := A ∈ S ∧ B ∈ S ∧ ∃ k, anc A = some k ∧ anc B = some k
  have use_idx : ∀ idx : Fin 5,
      (∀ i j : Fin sp2dLines.length, i.val < j.val → sp2dCols idx i = sp2dCols idx j →
        i.val ∉ ({2, 3, 4} : Finset ℕ) → ¬ same (sp2dLines.get i) (sp2dLines.get j)) →
      ∃ c : Finset (Fin 6) → Fin 6, ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
    intro idx hok
    refine color_of_line_list5 anc sp2dLines hS_sub (sp2dCols idx) (sp2dCols_disj idx) ?_
    intro i j hlt hc hiS hjS k hanc
    by_cases hi234 : i.val ∈ ({2, 3, 4} : Finset ℕ)
    · exact hno_k0_pair i j hlt hi234 hjS (hcol_ne_234 idx i j hlt hi234 hc) k hanc
    · exact hok i j hlt hc hi234 ⟨hiS, hjS, k, hanc⟩
  by_cases h56 : same {0, 4} {1, 5}
  · refine use_idx 4 fun i j hlt hc hi234 hs => ?_
    have hcases := (sp2dCols_same 4 i j hlt hc).resolve_left hi234
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : sp2dLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      exact not_same_of_non_disj anc hdisj h56.1 h56.2.1 hs.2.1 (by decide) (by decide) h56.2.2 hs.2.2
    · have hi' : sp2dLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      have h56' : ∃ k, anc {1, 5} = some k ∧ anc {0, 4} = some k := by
        obtain ⟨k, h1, h2⟩ := h56.2.2; exact ⟨k, h2, h1⟩
      exact not_same_of_non_disj anc hdisj h56.2.1 h56.1 hs.2.1 (by decide) (by decide) h56' hs.2.2
  by_cases h57 : same {0, 4} {2, 3}
  · refine use_idx 3 fun i j hlt hc hi234 hs => ?_
    have hcases := (sp2dCols_same 3 i j hlt hc).resolve_left hi234
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : sp2dLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      exact not_same_of_non_disj anc hdisj h57.1 h57.2.1 hs.2.1 (by decide) (by decide) h57.2.2 hs.2.2
    · have hi' : sp2dLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {0, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      have h57' : ∃ k, anc {2, 3} = some k ∧ anc {0, 4} = some k := by
        obtain ⟨k, h1, h2⟩ := h57.2.2; exact ⟨k, h2, h1⟩
      exact not_same_of_non_disj anc hdisj h57.2.1 h57.1 hs.2.1 (by decide) (by decide) h57' hs.2.2
  by_cases h67 : same {1, 5} {2, 3}
  · refine use_idx 2 fun i j hlt hc hi234 hs => ?_
    have hcases := (sp2dCols_same 2 i j hlt hc).resolve_left hi234
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : sp2dLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      exact not_same_of_non_disj anc hdisj h67.1 h67.2.1 hs.2.1 (by decide) (by decide) h67.2.2 hs.2.2
    · have hi' : sp2dLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {0, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      have h67' : ∃ k, anc {2, 3} = some k ∧ anc {1, 5} = some k := by
        obtain ⟨k, h1, h2⟩ := h67.2.2; exact ⟨k, h2, h1⟩
      exact not_same_of_non_disj anc hdisj h67.2.1 h67.1 hs.2.1 (by decide) (by decide) h67' hs.2.2
  · refine use_idx 1 fun i j hlt hc hi234 hs => ?_
    have hcases := (sp2dCols_same 1 i j hlt hc).resolve_left hi234
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : sp2dLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {1, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs; exact h56 hs
    · have hi' : sp2dLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs; exact h57 hs
    · have hi' : sp2dLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2dLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs; exact h67 hs

/-! ### 4b. Unieke 3-lijn (`T = {0,1,2}`, `k₀ = {{0,3},{1,4},{2,5}}`) -/

private def sp1tLines : List (Finset (Fin 6)) :=
  [{0, 1, 2}, {0, 3}, {1, 4}, {2, 5},
   {0, 4}, {1, 5}, {2, 3}, {0, 5}, {1, 3}, {2, 4},
   {4, 5}, {3, 5}, {3, 4}]

private def sp1tCols (idx : Fin 9) (i : Fin sp1tLines.length) : Fin 6 :=
  match idx with
  | 0 => ([2, 3, 4, 5,  0, 0, 0, 1, 1, 1,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- C_E
  | 1 => ([3, 0, 2, 1,  1, 0, 2, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- 01
  | 2 => ([4, 0, 2, 1,  1, 0, 2, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- 02
  | 3 => ([3, 0, 2, 1,  1, 5, 2, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- B1
  | 4 => ([4, 0, 2, 1,  1, 5, 2, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- B2
  | 5 => ([4, 0, 2, 1,  1, 0, 3, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- C1
  | 6 => ([5, 0, 2, 1,  1, 0, 3, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- C2
  | 7 => ([4, 0, 2, 1,  1, 5, 3, 2, 1, 0,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- BC1
  | 8 => ([5, 0, 2, 1,  1, 0, 3, 2, 1, 4,  3, 4, 5] : List (Fin 6)).getD i.val 0 -- BC2

private def sp1tMask (i : Fin sp1tLines.length) : Nat :=
  ([7, 9, 18, 36, 17, 34, 12, 33, 10, 20, 48, 40, 24] : List Nat).getD i.val 0

private theorem sp1tMask_mem :
    ∀ i : Fin sp1tLines.length, ∀ x : Fin 6,
      x ∈ sp1tLines.get i ↔ ((sp1tMask i >>> x.val) &&& 1 = 1) := by decide

private theorem sp1tCols_disj_mask :
    ∀ idx : Fin 9, ∀ i j : Fin sp1tLines.length, i ≠ j → sp1tCols idx i = sp1tCols idx j →
      (sp1tMask i &&& sp1tMask j) = 0 := by
  intro idx; fin_cases idx <;> decide

private theorem sp1tCols_disj :
    ∀ idx : Fin 9, ∀ i j : Fin sp1tLines.length, i ≠ j → sp1tCols idx i = sp1tCols idx j →
      Disjoint (sp1tLines.get i) (sp1tLines.get j) := by
  intro idx i j hij hc
  rw [disjoint_left]; intro x hxi hxj
  exact bit_and_zero_of_and_zero (sp1tCols_disj_mask idx i j hij hc)
    ((sp1tMask_mem i x).1 hxi) ((sp1tMask_mem j x).1 hxj)

private theorem sp1t_ne_123 :
    ∀ j : Fin sp1tLines.length, j.val ≠ 1 → j.val ≠ 2 → j.val ≠ 3 →
      sp1tLines.get j ≠ {0, 3} ∧ sp1tLines.get j ≠ {1, 4} ∧ sp1tLines.get j ≠ {2, 5} := by decide

private theorem sp1t_col_ne_123 :
    ∀ idx : Fin 9, ∀ i j : Fin sp1tLines.length, i.val < j.val →
      i.val ∈ ({1, 2, 3} : Finset ℕ) → sp1tCols idx i = sp1tCols idx j →
      j.val ∉ ({1, 2, 3} : Finset ℕ) := by
  intro idx; fin_cases idx <;> decide

private theorem sp1tCols_same (idx : Fin 9) :
    ∀ i j : Fin sp1tLines.length, i.val < j.val → sp1tCols idx i = sp1tCols idx j →
      i.val ∈ ({1, 2, 3} : Finset ℕ) ∨
      match idx with
      | 0 => (i.val = 4 ∧ j.val = 5) ∨ (i.val = 4 ∧ j.val = 6) ∨ (i.val = 5 ∧ j.val = 6) ∨
             (i.val = 7 ∧ j.val = 8) ∨ (i.val = 7 ∧ j.val = 9) ∨ (i.val = 8 ∧ j.val = 9)
      | 1 => (i.val = 0 ∧ j.val = 10) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 9) ∨ (i.val = 6 ∧ j.val = 7)
      | 2 => (i.val = 0 ∧ j.val = 11) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 9) ∨ (i.val = 6 ∧ j.val = 7)
      | 3 => (i.val = 0 ∧ j.val = 10) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = 7)
      | 4 => (i.val = 0 ∧ j.val = 11) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = 7)
      | 5 => (i.val = 0 ∧ j.val = 11) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 9) ∨ (i.val = 6 ∧ j.val = 10)
      | 6 => (i.val = 0 ∧ j.val = 12) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 9) ∨ (i.val = 6 ∧ j.val = 10)
      | 7 => (i.val = 0 ∧ j.val = 11) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = 10)
      | 8 => (i.val = 0 ∧ j.val = 12) ∨ (i.val = 4 ∧ j.val = 8) ∨ (i.val = 6 ∧ j.val = 10) ∨ (i.val = 9 ∧ j.val = 11) := by
  fin_cases idx <;> decide

private theorem sp1t_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) ∈ sp1tLines := by decide

private theorem sp6_unique_triple_r3_notA {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (huniq : ∀ M ∈ S, M ≠ {0, 1, 2} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {k₀ : Fin 5}
    (h03 : ({0, 3} : Finset (Fin 6)) ∈ S) (h14 : ({1, 4} : Finset (Fin 6)) ∈ S)
    (h25 : ({2, 5} : Finset (Fin 6)) ∈ S)
    (ha03 : anc {0, 3} = some k₀) (ha14 : anc {1, 4} = some k₀) (ha25 : anc {2, 5} = some k₀)
    (hnotA : ¬ (({0, 4} : Finset (Fin 6)) ∈ S ∧ ({1, 3} : Finset (Fin 6)) ∈ S ∧
      ∃ k, anc {0, 4} = some k ∧ anc {1, 3} = some k)) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp1tLines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (huniq M hM h1)
    have hnot : ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) := fun hsub =>
      h1 (ls6_eq hS hM hT huv (by simp) (by simp) (hsub (by simp)) (hsub (by simp)))
    exact sp1t_pair_outside u v huv hnot
  have hcov : ({0, 3} : Finset (Fin 6)) ∪ {1, 4} ∪ {2, 5} = univ := by decide
  let same (A B : Finset (Fin 6)) : Prop := A ∈ S ∧ B ∈ S ∧ ∃ k, anc A = some k ∧ anc B = some k
  have use_idx : ∀ idx : Fin 9,
      (∀ i j : Fin sp1tLines.length, i.val < j.val → sp1tCols idx i = sp1tCols idx j →
        i.val ∉ ({1, 2, 3} : Finset ℕ) → ¬ same (sp1tLines.get i) (sp1tLines.get j)) →
      ∃ c : Finset (Fin 6) → Fin 6, ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
    intro idx hok
    refine color_of_line_list5 anc sp1tLines hS_sub (sp1tCols idx) (sp1tCols_disj idx) ?_
    intro i j hlt hc hiS hjS k hanc
    by_cases hi123 : i.val ∈ ({1, 2, 3} : Finset ℕ)
    · have hi_k0 : anc (sp1tLines.get i) = some k₀ := by
        simp only [mem_insert, mem_singleton] at hi123
        rcases hi123 with h | h | h <;> rcases i with ⟨_, _⟩ <;> subst h
        · exact ha03
        · exact ha14
        · exact ha25
      have hk : k = k₀ := Option.some.inj (hanc.1.symm.trans hi_k0)
      subst hk
      have hjnot := sp1t_col_ne_123 idx i j hlt hi123 hc
      have hjne : sp1tLines.get j ≠ {0, 3} ∧ sp1tLines.get j ≠ {1, 4} ∧ sp1tLines.get j ≠ {2, 5} := by
        simp only [mem_insert, mem_singleton, not_or] at hjnot
        exact sp1t_ne_123 j hjnot.1 hjnot.2.1 hjnot.2.2
      exact anc_ne_of_cover6 anc hdisj h03 h14 h25 hjS ha03 ha14 ha25 hcov
        (card_pos.1 (by have := hS.size_ge _ hjS; omega)) hjne.1 hjne.2.1 hjne.2.2 hanc.2
    · exact hok i j hlt hc hi123 ⟨hiS, hjS, k, hanc⟩
  have hnotA' : ¬ same {0, 4} {1, 3} := hnotA
  by_cases hB : same {1, 5} {2, 4}
  · by_cases hC : same {2, 3} {0, 5}
    · by_cases h011 : same {0, 1, 2} {3, 5}
      · refine use_idx 8 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 8 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj h011.1 h011.2.1 hs.2.1 (by decide) (by decide) h011.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {4, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hC.1 hC.2.1 hs.2.1 (by decide) (by decide) hC.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {2, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          have hB' : ∃ k, anc {2, 4} = some k ∧ anc {1, 5} = some k := by
            obtain ⟨k, h1, h2⟩ := hB.2.2; exact ⟨k, h2, h1⟩
          exact not_same_of_non_disj anc hdisj hB.2.1 hB.1 hs.2.1 (by decide) (by decide) hB' hs.2.2
      · refine use_idx 7 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 7 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact h011 hs
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hB.1 hB.2.1 hs.2.1 (by decide) (by decide) hB.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {4, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hC.1 hC.2.1 hs.2.1 (by decide) (by decide) hC.2.2 hs.2.2
    · by_cases h010 : same {0, 1, 2} {4, 5}
      · refine use_idx 4 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 4 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj h010.1 h010.2.1 hs.2.1 (by decide) (by decide) h010.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hB.1 hB.2.1 hs.2.1 (by decide) (by decide) hB.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {0, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hC hs
      · refine use_idx 3 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 3 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {4, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact h010 hs
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hB.1 hB.2.1 hs.2.1 (by decide) (by decide) hB.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {0, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hC hs
  · by_cases hC : same {2, 3} {0, 5}
    · by_cases h011 : same {0, 1, 2} {3, 5}
      · refine use_idx 6 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 6 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj h011.1 h011.2.1 hs.2.1 (by decide) (by decide) h011.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hB hs
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {4, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hC.1 hC.2.1 hs.2.1 (by decide) (by decide) hC.2.2 hs.2.2
      · refine use_idx 5 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 5 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact h011 hs
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hB hs
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {4, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj hC.1 hC.2.1 hs.2.1 (by decide) (by decide) hC.2.2 hs.2.2
    · by_cases h010 : same {0, 1, 2} {4, 5}
      · refine use_idx 2 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 2 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {3, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs
          exact not_same_of_non_disj anc hdisj h010.1 h010.2.1 hs.2.1 (by decide) (by decide) h010.2.2 hs.2.2
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hB hs
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {0, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hC hs
      · refine use_idx 1 fun i j hlt hc hi123 hs => ?_
        rcases (sp1tCols_same 1 i j hlt hc).resolve_left hi123 with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : sp1tLines.get i = {0, 1, 2} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {4, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact h010 hs
        · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hnotA' hs
        · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hB hs
        · have hi' : sp1tLines.get i = {2, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
          have hj' : sp1tLines.get j = {0, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
          rw [hi', hj'] at hs; exact hC hs

theorem sp6_unique_triple_r3_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT : ({0, 1, 2} : Finset (Fin 6)) ∈ S)
    (huniq : ∀ M ∈ S, M ≠ {0, 1, 2} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {k₀ : Fin 5}
    (h03 : ({0, 3} : Finset (Fin 6)) ∈ S) (h14 : ({1, 4} : Finset (Fin 6)) ∈ S)
    (h25 : ({2, 5} : Finset (Fin 6)) ∈ S)
    (ha03 : anc {0, 3} = some k₀) (ha14 : anc {1, 4} = some k₀) (ha25 : anc {2, 5} = some k₀) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  let same (A B : Finset (Fin 6)) : Prop := A ∈ S ∧ B ∈ S ∧ ∃ k, anc A = some k ∧ anc B = some k
  by_cases hA : same {0, 4} {1, 3}
  · by_cases hB : same {1, 5} {2, 4}
    · by_cases hC : same {2, 3} {0, 5}
      · -- Alle drie A, B, C gelden: gebruik C_E (idx = 0)!
        have hS_sub : ∀ M ∈ S, M ∈ sp1tLines := by
          intro M hM
          by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
          obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (huniq M hM h1)
          have hnot : ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) := fun hsub =>
            h1 (ls6_eq hS hM hT huv (by simp) (by simp) (hsub (by simp)) (hsub (by simp)))
          exact sp1t_pair_outside u v huv hnot
        have hcov : ({0, 3} : Finset (Fin 6)) ∪ {1, 4} ∪ {2, 5} = univ := by decide
        refine color_of_line_list5 anc sp1tLines hS_sub (sp1tCols 0) (sp1tCols_disj 0) ?_
        intro i j hlt hc hiS hjS k hanc
        by_cases hi123 : i.val ∈ ({1, 2, 3} : Finset ℕ)
        · have hi_k0 : anc (sp1tLines.get i) = some k₀ := by
            simp only [mem_insert, mem_singleton] at hi123
            rcases hi123 with h | h | h <;> rcases i with ⟨_, _⟩ <;> subst h
            · exact ha03
            · exact ha14
            · exact ha25
          have hk : k = k₀ := Option.some.inj (hanc.1.symm.trans hi_k0)
          subst hk
          have hjnot := sp1t_col_ne_123 0 i j hlt hi123 hc
          have hjne : sp1tLines.get j ≠ {0, 3} ∧ sp1tLines.get j ≠ {1, 4} ∧ sp1tLines.get j ≠ {2, 5} := by
            simp only [mem_insert, mem_singleton, not_or] at hjnot
            exact sp1t_ne_123 j hjnot.1 hjnot.2.1 hjnot.2.2
          exact anc_ne_of_cover6 anc hdisj h03 h14 h25 hjS ha03 ha14 ha25 hcov
            (card_pos.1 (by have := hS.size_ge _ hjS; omega)) hjne.1 hjne.2.1 hjne.2.2 hanc.2
        · have hs : same (sp1tLines.get i) (sp1tLines.get j) := ⟨hiS, hjS, k, hanc⟩
          rcases (sp1tCols_same 0 i j hlt hc).resolve_left hi123 with
              ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
            have hj' : sp1tLines.get j = {1, 5} := by rcases j with ⟨_, _⟩; subst hj; rfl
            rw [hi', hj'] at hs
            exact not_same_of_non_disj anc hdisj hA.1 hA.2.1 hs.2.1 (by decide) (by decide) hA.2.2 hs.2.2
          · have hi' : sp1tLines.get i = {0, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
            have hj' : sp1tLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
            rw [hi', hj'] at hs
            exact not_same_of_non_disj anc hdisj hA.1 hA.2.1 hs.2.1 (by decide) (by decide) hA.2.2 hs.2.2
          · have hi' : sp1tLines.get i = {1, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
            have hj' : sp1tLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
            rw [hi', hj'] at hs
            exact not_same_of_non_disj anc hdisj hB.1 hB.2.1 hs.2.1 (by decide) (by decide) hB.2.2 hs.2.2
          · have hi' : sp1tLines.get i = {0, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
            have hj' : sp1tLines.get j = {1, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
            rw [hi', hj'] at hs
            have hC' : ∃ k, anc {0, 5} = some k ∧ anc {2, 3} = some k := by
              obtain ⟨k', h1, h2⟩ := hC.2.2; exact ⟨k', h2, h1⟩
            exact not_same_of_non_disj anc hdisj hC.2.1 hC.1 hs.2.1 (by decide) (by decide) hC' hs.2.2
          · have hi' : sp1tLines.get i = {0, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
            have hj' : sp1tLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
            rw [hi', hj'] at hs
            have hC' : ∃ k, anc {0, 5} = some k ∧ anc {2, 3} = some k := by
              obtain ⟨k', h1, h2⟩ := hC.2.2; exact ⟨k', h2, h1⟩
            exact not_same_of_non_disj anc hdisj hC.2.1 hC.1 hs.2.1 (by decide) (by decide) hC' hs.2.2
          · have hi' : sp1tLines.get i = {1, 3} := by rcases i with ⟨_, _⟩; subst hi; rfl
            have hj' : sp1tLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
            rw [hi', hj'] at hs
            have hA' : ∃ k, anc {1, 3} = some k ∧ anc {0, 4} = some k := by
              obtain ⟨k', h1, h2⟩ := hA.2.2; exact ⟨k', h2, h1⟩
            exact not_same_of_non_disj anc hdisj hA.2.1 hA.1 hs.2.1 (by decide) (by decide) hA' hs.2.2
      · -- ¬ C: roteer (0 2 1)(3 5 4) zodat C -> A!
        let π : Equiv.Perm (Fin 6) :=
          perm6L [1, 2, 0, 4, 5, 3] [2, 0, 1, 5, 3, 4] (by decide) (by decide)
        refine six_col5_of_perm anc π ?_
        have hT' : ({0, 1, 2} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
          mem_image.2 ⟨{0, 1, 2}, hT, by decide⟩
        have huniq' : ∀ M' ∈ S.image (fun M => M.map π.toEmbedding), M' ≠ {0, 1, 2} → M'.card = 2 := by
          intro M' hM' hne; obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
          rw [card_map]; exact huniq M hM (fun h => hne (by rw [h]; decide))
        have h03' : ({0, 3} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
          mem_image.2 ⟨{2, 5}, h25, by decide⟩
        have h14' : ({1, 4} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
          mem_image.2 ⟨{0, 3}, h03, by decide⟩
        have h25' : ({2, 5} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
          mem_image.2 ⟨{1, 4}, h14, by decide⟩
        have hmap04 : ({0, 4} : Finset (Fin 6)).map π.symm.toEmbedding = {2, 3} := by decide
        have hmap13 : ({1, 3} : Finset (Fin 6)).map π.symm.toEmbedding = {0, 5} := by decide
        have hmap03 : ({0, 3} : Finset (Fin 6)).map π.symm.toEmbedding = {2, 5} := by decide
        have hmap14 : ({1, 4} : Finset (Fin 6)).map π.symm.toEmbedding = {0, 3} := by decide
        have hmap25 : ({2, 5} : Finset (Fin 6)).map π.symm.toEmbedding = {1, 4} := by decide
        refine sp6_unique_triple_r3_notA (ls6_map_equiv hS π) hT' huniq' _ (anc5_disj_perm anc hdisj π)
          h03' h14' h25' (by rw [hmap03]; exact ha25) (by rw [hmap14]; exact ha03) (by rw [hmap25]; exact ha14) ?_
        rintro ⟨h1, h2, k, hk1, hk2⟩
        rw [hmap04] at hk1; rw [hmap13] at hk2
        have hS23 : ({2, 3} : Finset (Fin 6)) ∈ S := by
          obtain ⟨M, hM, hMeq⟩ := mem_image.1 h1
          have := congrArg (fun A => A.map π.symm.toEmbedding) hMeq
          have hinv : (M.map π.toEmbedding).map π.symm.toEmbedding = M := by ext z; simp
          rw [hinv, hmap04] at this; exact this ▸ hM
        have hS05 : ({0, 5} : Finset (Fin 6)) ∈ S := by
          obtain ⟨M, hM, hMeq⟩ := mem_image.1 h2
          have := congrArg (fun A => A.map π.symm.toEmbedding) hMeq
          have hinv : (M.map π.toEmbedding).map π.symm.toEmbedding = M := by ext z; simp
          rw [hinv, hmap13] at this; exact this ▸ hM
        exact hC ⟨hS23, hS05, k, hk1, hk2⟩
    · -- ¬ B: roteer (0 1 2)(3 4 5) zodat B -> A!
      let π : Equiv.Perm (Fin 6) :=
        perm6L [2, 0, 1, 5, 3, 4] [1, 2, 0, 4, 5, 3] (by decide) (by decide)
      refine six_col5_of_perm anc π ?_
      have hT' : ({0, 1, 2} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
        mem_image.2 ⟨{0, 1, 2}, hT, by decide⟩
      have huniq' : ∀ M' ∈ S.image (fun M => M.map π.toEmbedding), M' ≠ {0, 1, 2} → M'.card = 2 := by
        intro M' hM' hne; obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
        rw [card_map]; exact huniq M hM (fun h => hne (by rw [h]; decide))
      have h03' : ({0, 3} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
        mem_image.2 ⟨{1, 4}, h14, by decide⟩
      have h14' : ({1, 4} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
        mem_image.2 ⟨{2, 5}, h25, by decide⟩
      have h25' : ({2, 5} : Finset (Fin 6)) ∈ S.image (fun M => M.map π.toEmbedding) :=
        mem_image.2 ⟨{0, 3}, h03, by decide⟩
      have hmap04 : ({0, 4} : Finset (Fin 6)).map π.symm.toEmbedding = {1, 5} := by decide
      have hmap13 : ({1, 3} : Finset (Fin 6)).map π.symm.toEmbedding = {2, 4} := by decide
      have hmap03 : ({0, 3} : Finset (Fin 6)).map π.symm.toEmbedding = {1, 4} := by decide
      have hmap14 : ({1, 4} : Finset (Fin 6)).map π.symm.toEmbedding = {2, 5} := by decide
      have hmap25 : ({2, 5} : Finset (Fin 6)).map π.symm.toEmbedding = {0, 3} := by decide
      refine sp6_unique_triple_r3_notA (ls6_map_equiv hS π) hT' huniq' _ (anc5_disj_perm anc hdisj π)
        h03' h14' h25' (by rw [hmap03]; exact ha14) (by rw [hmap14]; exact ha25) (by rw [hmap25]; exact ha03) ?_
      rintro ⟨h1, h2, k, hk1, hk2⟩
      rw [hmap04] at hk1; rw [hmap13] at hk2
      have hS15 : ({1, 5} : Finset (Fin 6)) ∈ S := by
        obtain ⟨M, hM, hMeq⟩ := mem_image.1 h1
        have := congrArg (fun A => A.map π.symm.toEmbedding) hMeq
        have hinv : (M.map π.toEmbedding).map π.symm.toEmbedding = M := by ext z; simp
        rw [hinv, hmap04] at this; exact this ▸ hM
      have hS24 : ({2, 4} : Finset (Fin 6)) ∈ S := by
        obtain ⟨M, hM, hMeq⟩ := mem_image.1 h2
        have := congrArg (fun A => A.map π.symm.toEmbedding) hMeq
        have hinv : (M.map π.toEmbedding).map π.symm.toEmbedding = M := by ext z; simp
        rw [hinv, hmap13] at this; exact this ▸ hM
      exact hB ⟨hS15, hS24, k, hk1, hk2⟩
  · exact sp6_unique_triple_r3_notA hS hT huniq anc hdisj h03 h14 h25 ha03 ha14 ha25 hA

/-! ### 4c. Twee snijdende 3-lijnen (`{0,1,2}`, `{0,3,4}`, `k₀ = {{0,5},{1,3},{2,4}}`) -/

private def sp2iLines : List (Finset (Fin 6)) :=
  [{0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}]

private def sp2iCols (idx : Fin 3) (i : Fin sp2iLines.length) : Fin 6 :=
  match idx with
  | 0 => ([0, 2, 1, 3, 4,  3, 5, 1, 0, 0, 2] : List (Fin 6)).getD i.val 0 -- same non-k0: (3,5),(8,9)
  | 1 => ([0, 2, 1, 3, 4,  4, 5, 1, 3, 0, 2] : List (Fin 6)).getD i.val 0 -- same non-k0: (3,8),(4,5)
  | 2 => ([0, 2, 1, 3, 4,  3, 5, 1, 0, 4, 2] : List (Fin 6)).getD i.val 0 -- same non-k0: (3,5),(4,9)

private def sp2iMask (i : Fin sp2iLines.length) : Nat :=
  ([33, 34, 36, 40, 48, 7, 25, 10, 18, 12, 20] : List Nat).getD i.val 0

private theorem sp2iMask_mem :
    ∀ i : Fin sp2iLines.length, ∀ x : Fin 6,
      x ∈ sp2iLines.get i ↔ ((sp2iMask i >>> x.val) &&& 1 = 1) := by decide

private theorem sp2iCols_disj_mask :
    ∀ idx : Fin 3, ∀ i j : Fin sp2iLines.length, i ≠ j → sp2iCols idx i = sp2iCols idx j →
      (sp2iMask i &&& sp2iMask j) = 0 := by
  intro idx; fin_cases idx <;> decide

private theorem sp2iCols_disj :
    ∀ idx : Fin 3, ∀ i j : Fin sp2iLines.length, i ≠ j → sp2iCols idx i = sp2iCols idx j →
      Disjoint (sp2iLines.get i) (sp2iLines.get j) := by
  intro idx i j hij hc
  rw [disjoint_left]; intro x hxi hxj
  exact bit_and_zero_of_and_zero (sp2iCols_disj_mask idx i j hij hc)
    ((sp2iMask_mem i x).1 hxi) ((sp2iMask_mem j x).1 hxj)

private theorem sp2i_ne_k0 :
    ∀ j : Fin sp2iLines.length, j.val ≠ 0 → j.val ≠ 7 → j.val ≠ 10 →
      sp2iLines.get j ≠ {0, 5} ∧ sp2iLines.get j ≠ {1, 3} ∧ sp2iLines.get j ≠ {2, 4} := by decide

private theorem sp2i_col_ne_k0 :
    ∀ idx : Fin 3, ∀ i j : Fin sp2iLines.length, i.val < j.val →
      i.val ∈ ({0, 7, 10} : Finset ℕ) → sp2iCols idx i = sp2iCols idx j →
      j.val ∉ ({0, 7, 10} : Finset ℕ) := by
  intro idx; fin_cases idx <;> decide

private theorem sp2i_col_ne_k0_r :
    ∀ idx : Fin 3, ∀ i j : Fin sp2iLines.length, i.val < j.val →
      j.val ∈ ({0, 7, 10} : Finset ℕ) → sp2iCols idx i = sp2iCols idx j →
      i.val ∉ ({0, 7, 10} : Finset ℕ) := by
  intro idx; fin_cases idx <;> decide

private theorem sp2iCols_same (idx : Fin 3) :
    ∀ i j : Fin sp2iLines.length, i.val < j.val → sp2iCols idx i = sp2iCols idx j →
      i.val ∈ ({0, 7, 10} : Finset ℕ) ∨ j.val ∈ ({0, 7, 10} : Finset ℕ) ∨
      match idx with
      | 0 => (i.val = 3 ∧ j.val = 5) ∨ (i.val = 8 ∧ j.val = 9)
      | 1 => (i.val = 3 ∧ j.val = 8) ∨ (i.val = 4 ∧ j.val = 5)
      | 2 => (i.val = 3 ∧ j.val = 5) ∨ (i.val = 4 ∧ j.val = 9) := by
  fin_cases idx <;> decide

private theorem sp2i_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({0, 3, 4} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) ∈ sp2iLines := by decide

theorem sp6_two_inter_triples_r3_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S) (hT2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S)
    (hno3 : ∀ M ∈ S, M ≠ {0, 1, 2} → M ≠ {0, 3, 4} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {k₀ : Fin 5}
    (h05 : ({0, 5} : Finset (Fin 6)) ∈ S) (h13 : ({1, 3} : Finset (Fin 6)) ∈ S)
    (h24 : ({2, 4} : Finset (Fin 6)) ∈ S)
    (ha05 : anc {0, 5} = some k₀) (ha13 : anc {1, 3} = some k₀) (ha24 : anc {2, 4} = some k₀) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp2iLines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    by_cases h2 : M = {0, 3, 4}; · rw [h2]; decide
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (hno3 M hM h1 h2)
    have hnot : ∀ A ∈ S, ({u, v} : Finset (Fin 6)) ≠ A → ¬ ({u, v} ⊆ A) := fun A hAS hne hsub =>
      hne (ls6_eq hS hM hAS huv (by simp) (by simp) (hsub (by simp)) (hsub (by simp)))
    exact sp2i_pair_outside u v huv (hnot _ hT1 h1) (hnot _ hT2 h2)
  have hcov : ({0, 5} : Finset (Fin 6)) ∪ {1, 3} ∪ {2, 4} = univ := by decide
  let same (A B : Finset (Fin 6)) : Prop := A ∈ S ∧ B ∈ S ∧ ∃ k, anc A = some k ∧ anc B = some k
  have use_idx : ∀ idx : Fin 3,
      (∀ i j : Fin sp2iLines.length, i.val < j.val → sp2iCols idx i = sp2iCols idx j →
        i.val ∉ ({0, 7, 10} : Finset ℕ) → j.val ∉ ({0, 7, 10} : Finset ℕ) →
        ¬ same (sp2iLines.get i) (sp2iLines.get j)) →
      ∃ c : Finset (Fin 6) → Fin 6, ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
    intro idx hok
    refine color_of_line_list5 anc sp2iLines hS_sub (sp2iCols idx) (sp2iCols_disj idx) ?_
    intro i j hlt hc hiS hjS k hanc
    by_cases hi0 : i.val ∈ ({0, 7, 10} : Finset ℕ)
    · have hi_k0 : anc (sp2iLines.get i) = some k₀ := by
        simp only [mem_insert, mem_singleton] at hi0
        rcases hi0 with h | h | h <;> rcases i with ⟨_, _⟩ <;> subst h
        · exact ha05
        · exact ha13
        · exact ha24
      have hk : k = k₀ := Option.some.inj (hanc.1.symm.trans hi_k0)
      subst hk
      have hjnot := sp2i_col_ne_k0 idx i j hlt hi0 hc
      have hjne : sp2iLines.get j ≠ {0, 5} ∧ sp2iLines.get j ≠ {1, 3} ∧ sp2iLines.get j ≠ {2, 4} := by
        simp only [mem_insert, mem_singleton, not_or] at hjnot
        exact sp2i_ne_k0 j hjnot.1 hjnot.2.1 hjnot.2.2
      exact anc_ne_of_cover6 anc hdisj h05 h13 h24 hjS ha05 ha13 ha24 hcov
        (card_pos.1 (by have := hS.size_ge _ hjS; omega)) hjne.1 hjne.2.1 hjne.2.2 hanc.2
    · by_cases hj0 : j.val ∈ ({0, 7, 10} : Finset ℕ)
      · have hj_k0 : anc (sp2iLines.get j) = some k₀ := by
          simp only [mem_insert, mem_singleton] at hj0
          rcases hj0 with h | h | h <;> rcases j with ⟨_, _⟩ <;> subst h
          · exact ha05
          · exact ha13
          · exact ha24
        have hk : k = k₀ := Option.some.inj (hanc.2.symm.trans hj_k0)
        subst hk
        have hine : sp2iLines.get i ≠ {0, 5} ∧ sp2iLines.get i ≠ {1, 3} ∧ sp2iLines.get i ≠ {2, 4} := by
          simp only [mem_insert, mem_singleton, not_or] at hi0
          exact sp2i_ne_k0 i hi0.1 hi0.2.1 hi0.2.2
        exact anc_ne_of_cover6 anc hdisj h05 h13 h24 hiS ha05 ha13 ha24 hcov
          (card_pos.1 (by have := hS.size_ge _ hiS; omega)) hine.1 hine.2.1 hine.2.2 hanc.1
      · exact hok i j hlt hc hi0 hj0 ⟨hiS, hjS, k, hanc⟩
  by_cases h35 : same {3, 5} {0, 1, 2}
  · refine use_idx 1 fun i j hlt hc hi0 hj0 hs => ?_
    have hcases := ((sp2iCols_same 1 i j hlt hc).resolve_left hi0).resolve_left hj0
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : sp2iLines.get i = {3, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2iLines.get j = {1, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      exact not_same_of_non_disj anc hdisj h35.1 h35.2.1 hs.2.1 (by decide) (by decide) h35.2.2 hs.2.2
    · have hi' : sp2iLines.get i = {4, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
      have hj' : sp2iLines.get j = {0, 1, 2} := by rcases j with ⟨_, _⟩; subst hj; rfl
      rw [hi', hj'] at hs
      have h35' : ∃ k, anc {0, 1, 2} = some k ∧ anc {3, 5} = some k := by
        obtain ⟨k, h1, h2⟩ := h35.2.2; exact ⟨k, h2, h1⟩
      have hs' : ∃ k, anc {0, 1, 2} = some k ∧ anc {4, 5} = some k := by
        obtain ⟨k, h1, h2⟩ := hs.2.2; exact ⟨k, h2, h1⟩
      exact not_same_of_non_disj anc hdisj h35.2.1 h35.1 hs.1 (by decide) (by decide) h35' hs'
  · by_cases h89 : same {1, 4} {2, 3}
    · refine use_idx 2 fun i j hlt hc hi0 hj0 hs => ?_
      have hcases := ((sp2iCols_same 2 i j hlt hc).resolve_left hi0).resolve_left hj0
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hi' : sp2iLines.get i = {3, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
        have hj' : sp2iLines.get j = {0, 1, 2} := by rcases j with ⟨_, _⟩; subst hj; rfl
        rw [hi', hj'] at hs; exact h35 hs
      · have hi' : sp2iLines.get i = {4, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
        have hj' : sp2iLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
        rw [hi', hj'] at hs
        have h89' : ∃ k, anc {2, 3} = some k ∧ anc {1, 4} = some k := by
          obtain ⟨k, h1, h2⟩ := h89.2.2; exact ⟨k, h2, h1⟩
        have hs' : ∃ k, anc {2, 3} = some k ∧ anc {4, 5} = some k := by
          obtain ⟨k, h1, h2⟩ := hs.2.2; exact ⟨k, h2, h1⟩
        exact not_same_of_non_disj anc hdisj h89.2.1 h89.1 hs.1 (by decide) (by decide) h89' hs'
    · refine use_idx 0 fun i j hlt hc hi0 hj0 hs => ?_
      have hcases := ((sp2iCols_same 0 i j hlt hc).resolve_left hi0).resolve_left hj0
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hi' : sp2iLines.get i = {3, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
        have hj' : sp2iLines.get j = {0, 1, 2} := by rcases j with ⟨_, _⟩; subst hj; rfl
        rw [hi', hj'] at hs; exact h35 hs
      · have hi' : sp2iLines.get i = {1, 4} := by rcases i with ⟨_, _⟩; subst hi; rfl
        have hj' : sp2iLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
        rw [hi', hj'] at hs; exact h89 hs

/-! ### 4d. Drie snijdende 3-lijnen (`sp3iLines`, `k₀ = {{0,5},{1,4},{2,3}}`) — één universele kleuring! -/

private def sp3iLines : List (Finset (Fin 6)) :=
  [{0, 5}, {1, 3, 5}, {2, 5}, {4, 5}, {0, 1, 2}, {0, 3, 4}, {1, 4}, {2, 3}, {2, 4}]

private def sp3iCol : Fin sp3iLines.length → Fin 6 :=
  fun i => ([0, 3, 1, 2, 4, 5, 1, 2, 0] : List (Fin 6)).getD i.val 0

private theorem sp3iCol_disj :
    ∀ i j : Fin sp3iLines.length, i ≠ j → sp3iCol i = sp3iCol j →
      Disjoint (sp3iLines.get i) (sp3iLines.get j) := by decide

private theorem sp3iCol_same :
    ∀ i j : Fin sp3iLines.length, i.val < j.val → sp3iCol i = sp3iCol j →
      (i.val = 0 ∧ j.val = 8) ∨ (i.val = 2 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 7) := by decide

private theorem sp3i_pair_outside :
    ∀ u v : Fin 6, u ≠ v →
      ¬ ({u, v} ⊆ ({0, 1, 2} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({0, 3, 4} : Finset (Fin 6))) →
      ¬ ({u, v} ⊆ ({1, 3, 5} : Finset (Fin 6))) →
      ({u, v} : Finset (Fin 6)) ∈ sp3iLines := by decide

theorem sp6_three_inter_triples_r3_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (hT1 : ({0, 1, 2} : Finset (Fin 6)) ∈ S) (hT2 : ({0, 3, 4} : Finset (Fin 6)) ∈ S)
    (hT3 : ({1, 3, 5} : Finset (Fin 6)) ∈ S)
    (hno4 : ∀ M ∈ S, M ≠ {0, 1, 2} → M ≠ {0, 3, 4} → M ≠ {1, 3, 5} → M.card = 2)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    {k₀ : Fin 5}
    (h05 : ({0, 5} : Finset (Fin 6)) ∈ S) (h14 : ({1, 4} : Finset (Fin 6)) ∈ S)
    (h23 : ({2, 3} : Finset (Fin 6)) ∈ S)
    (ha05 : anc {0, 5} = some k₀) (ha14 : anc {1, 4} = some k₀) (ha23 : anc {2, 3} = some k₀) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  have hS_sub : ∀ M ∈ S, M ∈ sp3iLines := by
    intro M hM
    by_cases h1 : M = {0, 1, 2}; · rw [h1]; decide
    by_cases h2 : M = {0, 3, 4}; · rw [h2]; decide
    by_cases h3 : M = {1, 3, 5}; · rw [h3]; decide
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (hno4 M hM h1 h2 h3)
    have hnot : ∀ A ∈ S, ({u, v} : Finset (Fin 6)) ≠ A → ¬ ({u, v} ⊆ A) := fun A hAS hne hsub =>
      hne (ls6_eq hS hM hAS huv (by simp) (by simp) (hsub (by simp)) (hsub (by simp)))
    exact sp3i_pair_outside u v huv (hnot _ hT1 h1) (hnot _ hT2 h2) (hnot _ hT3 h3)
  have hcov : ({0, 5} : Finset (Fin 6)) ∪ {1, 4} ∪ {2, 3} = univ := by decide
  refine color_of_line_list5 anc sp3iLines hS_sub sp3iCol sp3iCol_disj ?_
  intro i j hlt hc hiS hjS k ⟨hk1, hk2⟩
  rcases sp3iCol_same i j hlt hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hi' : sp3iLines.get i = {0, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
    have hj' : sp3iLines.get j = {2, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
    rw [hi'] at hk1; rw [hj'] at hjS hk2
    have hk : k = k₀ := Option.some.inj (hk1.symm.trans ha05)
    subst hk
    exact anc_ne_of_cover6 anc hdisj h05 h14 h23 hjS ha05 ha14 ha23 hcov
      (by decide) (by decide) (by decide) (by decide) hk2
  · have hi' : sp3iLines.get i = {2, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
    have hj' : sp3iLines.get j = {1, 4} := by rcases j with ⟨_, _⟩; subst hj; rfl
    rw [hi'] at hiS hk1; rw [hj'] at hk2
    have hk : k = k₀ := Option.some.inj (hk2.symm.trans ha14)
    subst hk
    exact anc_ne_of_cover6 anc hdisj h05 h14 h23 hiS ha05 ha14 ha23 hcov
      (by decide) (by decide) (by decide) (by decide) hk1
  · have hi' : sp3iLines.get i = {4, 5} := by rcases i with ⟨_, _⟩; subst hi; rfl
    have hj' : sp3iLines.get j = {2, 3} := by rcases j with ⟨_, _⟩; subst hj; rfl
    rw [hi'] at hiS hk1; rw [hj'] at hk2
    have hk : k = k₀ := Option.some.inj (hk2.symm.trans ha23)
    subst hk
    exact anc_ne_of_cover6 anc hdisj h05 h14 h23 hiS ha05 ha14 ha23 hcov
      (by decide) (by decide) (by decide) (by decide) hk1

/-! ## 5. Classificatie van alle 3-lijnen transversaal op `{{0,1},{2,3},{4,5}}` en hoofdstelling -/

private theorem perm_of_three_pairs {E1 E2 E3 : Finset (Fin 6)}
    (h1 : E1.card = 2) (h2 : E2.card = 2) (h3 : E3.card = 2)
    (d12 : Disjoint E1 E2) (d13 : Disjoint E1 E3) (d23 : Disjoint E2 E3) :
    ∃ π : Equiv.Perm (Fin 6),
      E1.map π.toEmbedding = {0, 1} ∧
      E2.map π.toEmbedding = {2, 3} ∧
      E3.map π.toEmbedding = {4, 5} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h1
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 h2
  obtain ⟨e, f, hef, rfl⟩ := card_eq_two.1 h3
  have ne_of : ∀ {u v : Fin 6} {A B : Finset (Fin 6)}, Disjoint A B → u ∈ A → v ∈ B → u ≠ v :=
    fun d hu hv h => disjoint_left.1 d hu (h ▸ hv)
  let fn : Fin 6 → Fin 6 := fun i => match i with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  have hac : a ≠ c := ne_of d12 (mem_insert_self a {b}) (mem_insert_self c {d})
  have had : a ≠ d := ne_of d12 (mem_insert_self a {b}) (mem_insert_of_mem (mem_singleton_self d))
  have hbc : b ≠ c := ne_of d12 (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_self c {d})
  have hbd : b ≠ d := ne_of d12 (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_of_mem (mem_singleton_self d))
  have hae : a ≠ e := ne_of d13 (mem_insert_self a {b}) (mem_insert_self e {f})
  have haf : a ≠ f := ne_of d13 (mem_insert_self a {b}) (mem_insert_of_mem (mem_singleton_self f))
  have hbe : b ≠ e := ne_of d13 (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_self e {f})
  have hbf : b ≠ f := ne_of d13 (mem_insert_of_mem (mem_singleton_self b)) (mem_insert_of_mem (mem_singleton_self f))
  have hce : c ≠ e := ne_of d23 (mem_insert_self c {d}) (mem_insert_self e {f})
  have hcf : c ≠ f := ne_of d23 (mem_insert_self c {d}) (mem_insert_of_mem (mem_singleton_self f))
  have hde : d ≠ e := ne_of d23 (mem_insert_of_mem (mem_singleton_self d)) (mem_insert_self e {f})
  have hdf : d ≠ f := ne_of d23 (mem_insert_of_mem (mem_singleton_self d)) (mem_insert_of_mem (mem_singleton_self f))
  have hinj : Function.Injective fn := by
    intro i j hij
    have hne : ∀ x y : Fin 6, x ≠ y → fn x ≠ fn y := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> dsimp [fn] <;> first
        | exact absurd rfl hxy
        | exact hab | exact hab.symm | exact hcd | exact hcd.symm | exact hef | exact hef.symm
        | exact hac | exact hac.symm | exact had | exact had.symm
        | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm
        | exact hae | exact hae.symm | exact haf | exact haf.symm
        | exact hbe | exact hbe.symm | exact hbf | exact hbf.symm
        | exact hce | exact hce.symm | exact hcf | exact hcf.symm
        | exact hde | exact hde.symm | exact hdf | exact hdf.symm
    by_contra hxy
    exact hne i j hxy hij
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective fn ((Finite.injective_iff_bijective).1 hinj)
  refine ⟨σ.symm, ?_, ?_, ?_⟩
  · ext x; simp only [mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact σ.symm_apply_eq.2 rfl
      · right; exact σ.symm_apply_eq.2 rfl
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, σ.symm_apply_eq.2 rfl⟩
      · exact ⟨b, Or.inr rfl, σ.symm_apply_eq.2 rfl⟩
  · ext x; simp only [mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact σ.symm_apply_eq.2 rfl
      · right; exact σ.symm_apply_eq.2 rfl
    · rintro (rfl | rfl)
      · exact ⟨c, Or.inl rfl, σ.symm_apply_eq.2 rfl⟩
      · exact ⟨d, Or.inr rfl, σ.symm_apply_eq.2 rfl⟩
  · ext x; simp only [mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact σ.symm_apply_eq.2 rfl
      · right; exact σ.symm_apply_eq.2 rfl
    · rintro (rfl | rfl)
      · exact ⟨e, Or.inl rfl, σ.symm_apply_eq.2 rfl⟩
      · exact ⟨f, Or.inr rfl, σ.symm_apply_eq.2 rfl⟩

/-- Alle 8 mogelijke 3-lijnen transversaal op `{{0,1},{2,3},{4,5}}`, geïndexeerd door `Fin 8` (de 3-kubus `Q₃`). -/
private def transTripleAt (i : Fin 8) : Finset (Fin 6) :=
  {⟨i.val % 2, by omega⟩, ⟨2 + (i.val / 2) % 2, by omega⟩, ⟨4 + i.val / 4, by omega⟩}

private def transTriples : Finset (Finset (Fin 6)) :=
  univ.image transTripleAt

/-- Elke 3-lijn in een `LinearSpace6` met `{0,1},{2,3},{4,5} ∈ S` is transversaal (geen `decide` over `Finset`). -/
private theorem triple_mem_trans {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (h01 : ({0, 1} : Finset (Fin 6)) ∈ S) (h23 : ({2, 3} : Finset (Fin 6)) ∈ S)
    (h45 : ({4, 5} : Finset (Fin 6)) ∈ S) {M : Finset (Fin 6)} (hM : M ∈ S) (hM3 : M.card = 3) :
    M ∈ transTriples := by
  have hm1 : (M ∩ {0, 1}).card ≤ 1 := hS.linear M hM {0, 1} h01 (by intro h; rw [h] at hM3; simp at hM3)
  have hm2 : (M ∩ {2, 3}).card ≤ 1 := hS.linear M hM {2, 3} h23 (by intro h; rw [h] at hM3; simp at hM3)
  have hm3 : (M ∩ {4, 5}).card ≤ 1 := hS.linear M hM {4, 5} h45 (by intro h; rw [h] at hM3; simp at hM3)
  have hU : M = (M ∩ {0, 1}) ∪ (M ∩ {2, 3}) ∪ (M ∩ {4, 5}) := by
    ext x; simp only [mem_union, mem_inter]; constructor
    · intro hx
      have hmem6 : x ∈ ({0, 1} : Finset (Fin 6)) ∨ x ∈ ({2, 3} : Finset (Fin 6)) ∨
          x ∈ ({4, 5} : Finset (Fin 6)) := by fin_cases x <;> decide
      rcases hmem6 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hle : M.card ≤ (M ∩ {0, 1}).card + (M ∩ {2, 3}).card + (M ∩ {4, 5}).card := by
    conv_lhs => rw [hU]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (M ∩ {0, 1}).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.1 (show (M ∩ {2, 3}).card = 1 by omega)
  obtain ⟨c, hc⟩ := card_eq_one.1 (show (M ∩ {4, 5}).card = 1 by omega)
  have haM : a ∈ M ∧ a ∈ ({0, 1} : Finset (Fin 6)) := mem_inter.1 (ha ▸ mem_singleton_self a)
  have hbM : b ∈ M ∧ b ∈ ({2, 3} : Finset (Fin 6)) := mem_inter.1 (hb ▸ mem_singleton_self b)
  have hcM : c ∈ M ∧ c ∈ ({4, 5} : Finset (Fin 6)) := mem_inter.1 (hc ▸ mem_singleton_self c)
  have hMeq : M = {a, b, c} := by
    rw [hU, ha, hb, hc]; ext x; simp
  have ha01 : a = 0 ∨ a = 1 := by simpa using haM.2
  have hb23 : b = 2 ∨ b = 3 := by simpa using hbM.2
  have hc45 : c = 4 ∨ c = 5 := by simpa using hcM.2
  rw [hMeq]
  unfold transTriples
  rcases ha01 with rfl | rfl <;> rcases hb23 with rfl | rfl <;> rcases hc45 with rfl | rfl
  · exact mem_image.2 ⟨0, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨4, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨2, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨6, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨1, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨5, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨3, mem_univ _, by decide⟩
  · exact mem_image.2 ⟨7, mem_univ _, by decide⟩

/-- Geen lijn van grootte `≥ 4` kan bestaan wanneer `{0,1},{2,3},{4,5} ∈ S`. -/
private theorem card_le_three_of_pairs {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (h01 : ({0, 1} : Finset (Fin 6)) ∈ S) (h23 : ({2, 3} : Finset (Fin 6)) ∈ S)
    (h45 : ({4, 5} : Finset (Fin 6)) ∈ S) {M : Finset (Fin 6)} (hM : M ∈ S) :
    M.card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ M.card := by omega
  have hm1 : (M ∩ {0, 1}).card ≤ 1 := hS.linear M hM {0, 1} h01 (by intro h; rw [h] at hge4; simp at hge4)
  have hm2 : (M ∩ {2, 3}).card ≤ 1 := hS.linear M hM {2, 3} h23 (by intro h; rw [h] at hge4; simp at hge4)
  have hm3 : (M ∩ {4, 5}).card ≤ 1 := hS.linear M hM {4, 5} h45 (by intro h; rw [h] at hge4; simp at hge4)
  have hU : M = (M ∩ {0, 1}) ∪ (M ∩ {2, 3}) ∪ (M ∩ {4, 5}) := by
    ext x; simp only [mem_union, mem_inter]; constructor
    · intro hx
      have hmem6 : x ∈ ({0, 1} : Finset (Fin 6)) ∨ x ∈ ({2, 3} : Finset (Fin 6)) ∨
          x ∈ ({4, 5} : Finset (Fin 6)) := by fin_cases x <;> decide
      rcases hmem6 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hle : M.card ≤ (M ∩ {0, 1}).card + (M ∩ {2, 3}).card + (M ∩ {4, 5}).card := by
    conv_lhs => rw [hU]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  omega

/-- Symmetrie van `{{0,1},{2,3},{4,5}}` geparametriseerd door `(pIdx : Fin 6, flMask : Fin 8)` (`48` stuks). -/
private def pairPermAt (pIdx : Fin 6) (fl : Fin 8) (x : Fin 6) : Fin 6 :=
  let p : List (Fin 3) := match pIdx with
    | 0 => [0, 1, 2] | 1 => [0, 2, 1] | 2 => [1, 0, 2]
    | 3 => [1, 2, 0] | 4 => [2, 0, 1] | 5 => [2, 1, 0]
  let blk : Fin 3 := ⟨x.val / 2, by omega⟩
  let bit := x.val % 2
  let nb := (p.getD blk.val 0).val
  let flip := (fl.val / (2 ^ blk.val)) % 2 == 1
  let nbit := if flip then 1 - bit else bit
  ⟨2 * nb + nbit, by
    have hnb : nb < 3 := (p.getD blk.val 0).isLt
    have hbit : bit < 2 := by omega
    have hnbit : nbit < 2 := by dsimp only [nbit]; split_ifs <;> omega
    omega⟩

/-- Actie van `(pIdx, fl)` op een 3-kubus-index `i : Fin 8` (pure bit-operaties, exact gelijk aan `transTripleAt`). -/
private def pairPermCube (pIdx : Fin 6) (fl : Fin 8) (i : Fin 8) : Fin 8 :=
  let v := i.val ^^^ fl.val
  let f0 := v % 2
  let f1 := (v / 2) % 2
  let f2 := (v / 4) % 2
  let r := match pIdx with
    | 0 => f0 + 2 * f1 + 4 * f2
    | 1 => f0 + 2 * f2 + 4 * f1
    | 2 => f1 + 2 * f0 + 4 * f2
    | 3 => f2 + 2 * f0 + 4 * f1
    | 4 => f1 + 2 * f2 + 4 * f0
    | 5 => f2 + 2 * f1 + 4 * f0
  ⟨r, by
    have h0 : f0 < 2 := by omega
    have h1 : f1 < 2 := by omega
    have h2 : f2 < 2 := by omega
    fin_cases pIdx <;> dsimp [r] <;> omega⟩

private theorem pairPermCube_mem :
    ∀ pIdx : Fin 6, ∀ fl : Fin 8, ∀ i : Fin 8, ∀ x : Fin 6,
      (pairPermAt pIdx fl ⟨i.val % 2, by omega⟩ = x ∨
       pairPermAt pIdx fl ⟨2 + (i.val / 2) % 2, by omega⟩ = x ∨
       pairPermAt pIdx fl ⟨4 + i.val / 4, by omega⟩ = x) ↔
      (x = ⟨(pairPermCube pIdx fl i).val % 2, by omega⟩ ∨
       x = ⟨2 + ((pairPermCube pIdx fl i).val / 2) % 2, by omega⟩ ∨
       x = ⟨4 + (pairPermCube pIdx fl i).val / 4, by omega⟩) := by decide

private theorem pairPermCube_eq (pIdx : Fin 6) (fl : Fin 8) (i : Fin 8) :
    (transTripleAt i).image (pairPermAt pIdx fl) = transTripleAt (pairPermCube pIdx fl i) := by
  ext x
  simp only [transTripleAt, image_insert, image_singleton, mem_insert, mem_singleton]
  simpa [eq_comm] using pairPermCube_mem pIdx fl i x

private theorem pairPermAt_inj :
    ∀ pIdx : Fin 6, ∀ fl : Fin 8, ∀ x y : Fin 6,
      pairPermAt pIdx fl x = pairPermAt pIdx fl y → x = y := by decide

private theorem pairPermAt_blocks :
    ∀ pIdx : Fin 6, ∀ fl : Fin 8,
      (pairPermAt pIdx fl 0).val / 2 = (pairPermAt pIdx fl 1).val / 2 ∧
      (pairPermAt pIdx fl 2).val / 2 = (pairPermAt pIdx fl 3).val / 2 ∧
      (pairPermAt pIdx fl 4).val / 2 = (pairPermAt pIdx fl 5).val / 2 := by decide

private theorem pair_of_same_block {x y : Fin 6} (hne : x ≠ y) (hb : x.val / 2 = y.val / 2) :
    ({x, y} : Finset (Fin 6)) ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset _) := by
  fin_cases x <;> fin_cases y <;> simp_all <;> decide

private theorem pairPermAt_preserves_pairs (pIdx : Fin 6) (fl : Fin 8) :
    (({0, 1} : Finset (Fin 6)).image (pairPermAt pIdx fl) ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset _)) ∧
    (({2, 3} : Finset (Fin 6)).image (pairPermAt pIdx fl) ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset _)) ∧
    (({4, 5} : Finset (Fin 6)).image (pairPermAt pIdx fl) ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset _)) := by
  have hb := pairPermAt_blocks pIdx fl
  have hinj := pairPermAt_inj pIdx fl
  rw [image_insert, image_singleton, image_insert, image_singleton, image_insert, image_singleton]
  exact ⟨pair_of_same_block (fun h => by have := hinj 0 1 h; simp at this) hb.1,
         pair_of_same_block (fun h => by have := hinj 2 3 h; simp at this) hb.2.1,
         pair_of_same_block (fun h => by have := hinj 4 5 h; simp at this) hb.2.2⟩

private theorem transTripleAt_inj : ∀ i j : Fin 8, transTripleAt i = transTripleAt j → i = j := by decide

/-- Twee indices `i ≠ j : Fin 8` hebben `|(transTripleAt i) ∩ (transTripleAt j)| ≤ 1` iff ze niet
aanliggend zijn in `Q₃` (`i ^^^ j ∉ {1, 2, 4}`). -/
private theorem transTriple_linear_iff :
    ∀ i j : Fin 8, i ≠ j →
      (((transTripleAt i ∩ transTripleAt j).card ≤ 1) ↔
        (i.val ^^^ j.val ≠ 1 ∧ i.val ^^^ j.val ≠ 2 ∧ i.val ^^^ j.val ≠ 4)) := by decide

/-- Directe normalisatie van elke onafhankelijke verzameling `m < 256` in `Q₃` (0 zoekwerk: `256` checks). -/
private def maskImg (pIdx : Fin 6) (fl : Fin 8) (m : Nat) : Nat :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).foldl (fun acc i =>
    if (m >>> i.val) &&& 1 == 1 then acc ||| (1 <<< (pairPermCube pIdx fl i).val) else acc) 0

private def firstBit8 (m : Nat) : Fin 8 :=
  if m &&& 1 == 1 then 0 else if (m >>> 1) &&& 1 == 1 then 1
  else if (m >>> 2) &&& 1 == 1 then 2 else if (m >>> 3) &&& 1 == 1 then 3
  else if (m >>> 4) &&& 1 == 1 then 4 else if (m >>> 5) &&& 1 == 1 then 5
  else if (m >>> 6) &&& 1 == 1 then 6 else 7

private def normQ3 (m : Nat) : Fin 6 × Fin 8 :=
  if m == 0 then (0, 0) else
  let fl := firstBit8 m
  let m' := maskImg 0 fl m
  let pIdx : Fin 6 :=
    if m' == 33 then 2
    else if m' == 9 then 5
    else if m' == 73 then 1
    else if m' == 41 then 5
    else 0
  (pIdx, fl)

private def isIndepQ3 (m : Nat) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all fun i =>
    if (m >>> i.val) &&& 1 == 0 then true else
    ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all fun j =>
      if (m >>> j.val) &&& 1 == 0 || i == j then true else
      let d := i.val ^^^ j.val
      d != 1 && d != 2 && d != 4

private def isCanonMask (m : Nat) : Bool :=
  m == 0 || m == 1 || m == 129 || m == 65 || m == 97 || m == 105

private def q3IndepClassified : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      let m := 16 * hi + lo
      if isIndepQ3 m then
        let pf := normQ3 m
        isCanonMask (maskImg pf.1 pf.2 m)
      else true

private theorem q3IndepClassified_ok : q3IndepClassified = true := by decide

private theorem q3IndepClassified_mem (m : Nat) (hm : m < 256) (hi : isIndepQ3 m = true) :
    isCanonMask (maskImg (normQ3 m).1 (normQ3 m).2 m) = true := by
  have h1 := List.all_eq_true.1 q3IndepClassified_ok (m / 16) (List.mem_range.2 (by omega))
  have h2 := List.all_eq_true.1 h1 (m % 16) (List.mem_range.2 (by omega))
  have heq : 16 * (m / 16) + m % 16 = m := by omega
  simpa only [heq, hi, ↓reduceIte] using h2

private theorem maskImg_bit (pIdx : Fin 6) (fl : Fin 8) (m : Nat) (_hm : m < 256) (j : Fin 8) :
    ((maskImg pIdx fl m >>> j.val) &&& 1 == 1) =
      ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).any
        (fun i => (m >>> i.val) &&& 1 == 1 && pairPermCube pIdx fl i == j) := by
  have h1 : ∀ (l : List (Fin 8)) (acc : Nat),
      ((l.foldl (fun a i => if (m >>> i.val) &&& 1 == 1 then a ||| (1 <<< (pairPermCube pIdx fl i).val) else a) acc >>> j.val) &&& 1 == 1) =
      (((acc >>> j.val) &&& 1 == 1) || l.any (fun i => (m >>> i.val) &&& 1 == 1 && pairPermCube pIdx fl i == j)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      by_cases hbit : (m >>> hd.val) &&& 1 == 1
      · simp only [hbit, ↓reduceIte, Bool.true_and]
        have hstep : (((acc ||| (1 <<< (pairPermCube pIdx fl hd).val)) >>> j.val) &&& 1 == 1) =
            (((acc >>> j.val) &&& 1 == 1) || (pairPermCube pIdx fl hd == j)) := by
          have hb : ((acc ||| (1 <<< (pairPermCube pIdx fl hd).val)) >>> j.val) &&& 1 =
              ((acc >>> j.val) &&& 1) ||| (((1 <<< (pairPermCube pIdx fl hd).val) >>> j.val) &&& 1) := by
            rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
          rw [hb]
          by_cases heq : pairPermCube pIdx fl hd = j
          · rw [heq]
            have hone : ((1 <<< j.val) >>> j.val) &&& 1 = 1 := by
              rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos _)]; rfl
            rw [hone]
            have hlt2 : (acc >>> j.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
            rcases (show (acc >>> j.val) &&& 1 = 0 ∨ (acc >>> j.val) &&& 1 = 1 by omega) with h | h <;> simp [h]
          · have hzero : ((1 <<< (pairPermCube pIdx fl hd).val) >>> j.val) &&& 1 = 0 := by
              have hne : (pairPermCube pIdx fl hd).val ≠ j.val := fun h => heq (Fin.ext h)
              have h1' : (1 <<< (pairPermCube pIdx fl hd).val).testBit j.val = false := by
                rw [Nat.testBit_shiftLeft]
                by_cases hle : (pairPermCube pIdx fl hd).val ≤ j.val
                · simp only [decide_eq_true hle, Bool.true_and]
                  cases hsub : j.val - (pairPermCube pIdx fl hd).val with
                  | zero => omega
                  | succ k =>
                    rw [Nat.testBit_eq_decide_div_mod_eq,
                      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0))]
                    rfl
                · simp [hle]
              simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using h1'
            simp [heq, hzero]
        rw [hstep, Bool.or_assoc]
      · have hbf : ((m >>> hd.val) &&& 1 == 1) = false := Bool.eq_false_iff.2 hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
  simpa [maskImg] using h1 [0, 1, 2, 3, 4, 5, 6, 7] 0

private def setOfMask (m : Nat) : Finset (Finset (Fin 6)) :=
  (univ.filter (fun i : Fin 8 => (m >>> i.val) &&& 1 == 1)).image transTripleAt

private theorem setOfMask_0 : setOfMask 0 = ∅ := by decide
private theorem setOfMask_1 : setOfMask 1 = {{0, 2, 4}} := by decide
private theorem setOfMask_129 : setOfMask 129 = {{0, 2, 4}, {1, 3, 5}} := by decide
private theorem setOfMask_65 : setOfMask 65 = {{0, 2, 4}, {0, 3, 5}} := by decide
private theorem setOfMask_97 : setOfMask 97 = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}} := by decide
private theorem setOfMask_105 : setOfMask 105 = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} := by decide

/-- Hoofdstelling van `H6ColorR3`: elke 6-punts lineaire ruimte met puntdisjuncte ankerklassen
in `Option (Fin 5)` is geldig 6-kleurbaar, tenzij het de unieke uitzondering `IsPaschK7` is. -/
theorem space6_r3_six_colorable {S : Finset (Finset (Fin 6))} (hS : LinearSpace6 S)
    (anc : Finset (Fin 6) → Option (Fin 5))
    (hdisj : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N)
    (hnotP : ¬ IsPaschK7 S anc) :
    ∃ c : Finset (Fin 6) → Fin 6,
      ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
        (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  -- Splits op r ≤ 2 vs ∃ k₀ met r(k₀) ≥ 3
  by_cases hr2 : ∀ k : Fin 5, (S.filter (fun M => anc M = some k)).card ≤ 2
  · exact space6_r2_of_fin5 hS anc hr2 hdisj
  push Not at hr2
  obtain ⟨k₀, hk₀3⟩ := hr2
  obtain ⟨E1, E2, E3, hE1f, hE2f, hE3f, h12, h13, h23⟩ := two_lt_card_iff.1 hk₀3
  obtain ⟨hE1S, haE1⟩ := mem_filter.1 hE1f
  obtain ⟨hE2S, haE2⟩ := mem_filter.1 hE2f
  obtain ⟨hE3S, haE3⟩ := mem_filter.1 hE3f
  have d12 := hdisj E1 hE1S E2 hE2S h12 k₀ haE1 haE2
  have d13 := hdisj E1 hE1S E3 hE3S h13 k₀ haE1 haE3
  have d23 := hdisj E2 hE2S E3 hE3S h23 k₀ haE2 haE3
  have hge1 := hS.size_ge E1 hE1S
  have hge2 := hS.size_ge E2 hE2S
  have hge3 := hS.size_ge E3 hE3S
  have hsum6 : E1.card + E2.card + E3.card ≤ 6 := by
    have := (card_le_univ (E1 ∪ E2 ∪ E3)).trans (by simp : (univ : Finset (Fin 6)).card ≤ 6)
    rwa [card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩), card_union_of_disjoint d12] at this
  have hE12 : E1.card = 2 := by omega
  have hE22 : E2.card = 2 := by omega
  have hE32 : E3.card = 2 := by omega
  -- Normaliseer {E1, E2, E3} naar {{0,1}, {2,3}, {4,5}}!
  obtain ⟨π0, hπ1, hπ2, hπ3⟩ := perm_of_three_pairs hE12 hE22 hE32 d12 d13 d23
  refine six_col5_of_perm anc π0 ?_
  set S1 := S.image (fun M => M.map π0.toEmbedding)
  set anc1 : Finset (Fin 6) → Option (Fin 5) := fun M' => anc (M'.map π0.symm.toEmbedding)
  have hS1 : LinearSpace6 S1 := ls6_map_equiv hS π0
  have hdisj1 := anc5_disj_perm anc hdisj π0
  have hnotP1 : ¬ IsPaschK7 S1 anc1 := fun h => hnotP ((isPaschK7_perm anc π0).1 h)
  have h01S : ({0, 1} : Finset (Fin 6)) ∈ S1 := hπ1 ▸ mem_image.2 ⟨E1, hE1S, rfl⟩
  have h23S : ({2, 3} : Finset (Fin 6)) ∈ S1 := hπ2 ▸ mem_image.2 ⟨E2, hE2S, rfl⟩
  have h45S : ({4, 5} : Finset (Fin 6)) ∈ S1 := hπ3 ▸ mem_image.2 ⟨E3, hE3S, rfl⟩
  have hinv0 : ∀ A : Finset (Fin 6), (A.map π0.toEmbedding).map π0.symm.toEmbedding = A := by
    intro A; ext z; simp
  have ha01 : anc1 {0, 1} = some k₀ := by
    show anc (({0, 1} : Finset (Fin 6)).map π0.symm.toEmbedding) = some k₀
    rw [← hπ1, hinv0]; exact haE1
  have ha23 : anc1 {2, 3} = some k₀ := by
    show anc (({2, 3} : Finset (Fin 6)).map π0.symm.toEmbedding) = some k₀
    rw [← hπ2, hinv0]; exact haE2
  have ha45 : anc1 {4, 5} = some k₀ := by
    show anc (({4, 5} : Finset (Fin 6)).map π0.symm.toEmbedding) = some k₀
    rw [← hπ3, hinv0]; exact haE3
  -- Verzamel de 3-lijnen Ts ⊆ transTriples van S1 als bitmask m < 256!
  let Ts : Finset (Finset (Fin 6)) := S1.filter (fun M => M.card = 3)
  have hTs_sub : Ts ⊆ transTriples := fun M hM =>
    triple_mem_trans hS1 h01S h23S h45S (mem_filter.1 hM).1 (mem_filter.1 hM).2
  let m : Nat := ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).foldl
    (fun acc i => if transTripleAt i ∈ Ts then acc ||| (1 <<< i.val) else acc) 0
  have hm_lt : m < 256 := by
    have hfold_lt : ∀ (l : List (Fin 8)) (acc : Nat), acc < 2 ^ 8 →
        l.foldl (fun a i => if transTripleAt i ∈ Ts then a ||| (1 <<< i.val) else a) acc < 2 ^ 8 := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons hd tl ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · refine Nat.or_lt_two_pow hacc ?_
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) hd.isLt
        · exact hacc
    exact hfold_lt [0, 1, 2, 3, 4, 5, 6, 7] 0 (by omega)
  have hm_bit : ∀ i : Fin 8, ((m >>> i.val) &&& 1 == 1) = true ↔ transTripleAt i ∈ Ts := by
    have htb_fold : ∀ (l : List (Fin 8)) (acc : Nat) (j : Fin 8),
        (l.foldl (fun a i => if transTripleAt i ∈ Ts then a ||| (1 <<< i.val) else a) acc).testBit j.val =
        (acc.testBit j.val || decide (j ∈ l ∧ transTripleAt j ∈ Ts)) := by
      intro l
      induction l with
      | nil => intro acc j; simp
      | cons hd tl ih =>
        intro acc j
        simp only [List.foldl_cons, ih]
        by_cases hhd : transTripleAt hd ∈ Ts
        · simp only [hhd, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases heq : hd = j
          · subst heq; simp [hhd]
          · have hne : hd.val ≠ j.val := fun h => heq (Fin.ext h)
            have h0 : (decide (hd.val ≤ j.val) && Nat.testBit 1 (j.val - hd.val)) = false := by
              by_cases hle : hd.val ≤ j.val
              · simp only [decide_eq_true hle, Bool.true_and]
                cases hsub : j.val - hd.val with
                | zero => omega
                | succ k =>
                  rw [Nat.testBit_eq_decide_div_mod_eq,
                    Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0))]
                  rfl
              · simp [hle]
            rw [h0, Bool.or_false]
            congr 1
            simp [Ne.symm heq]
        · simp only [hhd, ↓reduceIte]
          congr 1
          by_cases heq : hd = j
          · subst heq; simp [hhd]
          · simp [Ne.symm heq]
    intro i
    have hmem8 : i ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by fin_cases i <;> simp
    have htb : m.testBit i.val = decide (transTripleAt i ∈ Ts) := by
      simpa [m, hmem8] using htb_fold [0, 1, 2, 3, 4, 5, 6, 7] 0 i
    rw [beq_iff_eq, show (m >>> i.val) &&& 1 = 1 ↔ m.testBit i.val = true by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simp]
    rw [htb, decide_eq_true_iff]
  have hTs_indep : isIndepQ3 m = true := by
    unfold isIndepQ3
    rw [List.all_eq_true]; intro i _
    split_ifs with hi
    · rfl
    · rw [List.all_eq_true]; intro j _
      split_ifs with hj
      · rfl
      · simp only [Bool.and_eq_true, bne_iff_ne]
        have hi1 : ((m >>> i.val) &&& 1 == 1) = true := by
          have : (m >>> i.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          simp only [beq_iff_eq] at hi ⊢; omega
        have hj1 : ((m >>> j.val) &&& 1 == 1) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hj
          have : (m >>> j.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          simp only [beq_iff_eq]; omega
        have hij : i ≠ j := by simp only [Bool.or_eq_true, beq_iff_eq] at hj; exact fun h => hj (Or.inr h)
        have hTi : transTripleAt i ∈ S1 := (mem_filter.1 ((hm_bit i).1 hi1)).1
        have hTj : transTripleAt j ∈ S1 := (mem_filter.1 ((hm_bit j).1 hj1)).1
        have hlin := hS1.linear _ hTi _ hTj (fun h => hij (transTripleAt_inj i j h))
        obtain ⟨h1, h2, h3⟩ := (transTriple_linear_iff i j hij).1 hlin
        exact ⟨⟨h1, h2⟩, h3⟩
  set pIdx : Fin 6 := (normQ3 m).1
  set fl : Fin 8 := (normQ3 m).2
  have hcanon : isCanonMask (maskImg pIdx fl m) = true := q3IndepClassified_mem m hm_lt hTs_indep
  let f : Fin 6 → Fin 6 := pairPermAt pIdx fl
  have hf_inj : Function.Injective f := pairPermAt_inj pIdx fl
  let π1 : Equiv.Perm (Fin 6) := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hf_inj)
  refine six_col5_of_perm anc1 π1 ?_
  set S2 := S1.image (fun M => M.map π1.toEmbedding)
  set anc2 : Finset (Fin 6) → Option (Fin 5) := fun M' => anc1 (M'.map π1.symm.toEmbedding)
  have hS2 : LinearSpace6 S2 := ls6_map_equiv hS1 π1
  have hdisj2 := anc5_disj_perm anc1 hdisj1 π1
  have hnotP2 : ¬ IsPaschK7 S2 anc2 := fun h => hnotP1 ((isPaschK7_perm anc1 π1).1 h)
  have hmap_eq_img : ∀ A : Finset (Fin 6), A.map π1.toEmbedding = A.image f := by
    intro A; rw [map_eq_image]; rfl
  have hinv1 : ∀ A : Finset (Fin 6), (A.map π1.toEmbedding).map π1.symm.toEmbedding = A := by
    intro A; ext z; simp
  have hpres := pairPermAt_preserves_pairs pIdx fl
  have h3_in : ∀ P : Finset (Fin 6), P ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset _) →
      P ∈ S2 ∧ anc2 P = some k₀ := by
    have hinjImg : Set.InjOn (fun A : Finset (Fin 6) => A.image f)
        (({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6))) : Set _) := by
      intro A _ B _ h
      dsimp only at h
      rw [← hmap_eq_img, ← hmap_eq_img] at h
      have := congrArg (fun C => C.map π1.symm.toEmbedding) h
      simpa [hinv1] using this
    have hsurj : (({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset (Finset (Fin 6))).image
        (fun A : Finset (Fin 6) => A.image f)) =
        {({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} := by
      apply eq_of_subset_of_card_le
      · intro Q hQ; obtain ⟨A, hA, rfl⟩ := mem_image.1 hQ
        simp only [mem_insert, mem_singleton] at hA
        rcases hA with rfl | rfl | rfl
        · exact hpres.1
        · exact hpres.2.1
        · exact hpres.2.2
      · rw [card_image_of_injOn hinjImg]
    intro P hP
    rw [← hsurj] at hP
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
    rw [← hmap_eq_img]
    have hAS1 : A ∈ S1 ∧ anc1 A = some k₀ := by
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨h01S, ha01⟩
      · exact ⟨h23S, ha23⟩
      · exact ⟨h45S, ha45⟩
    exact ⟨mem_image.2 ⟨A, hAS1.1, rfl⟩,
      by show anc1 ((A.map π1.toEmbedding).map π1.symm.toEmbedding) = some k₀; rw [hinv1]; exact hAS1.2⟩
  have h01S2 : ({0, 1} : Finset (Fin 6)) ∈ S2 := (h3_in _ (by simp)).1
  have ha01_2 : anc2 {0, 1} = some k₀ := (h3_in _ (by simp)).2
  have h23S2 : ({2, 3} : Finset (Fin 6)) ∈ S2 := (h3_in _ (by simp)).1
  have ha23_2 : anc2 {2, 3} = some k₀ := (h3_in _ (by simp)).2
  have h45S2 : ({4, 5} : Finset (Fin 6)) ∈ S2 := (h3_in _ (by simp)).1
  have ha45_2 : anc2 {4, 5} = some k₀ := (h3_in _ (by simp)).2
  have hTs2_eq : S2.filter (fun M => M.card = 3) = setOfMask (maskImg pIdx fl m) := by
    ext M
    simp only [mem_filter, setOfMask, mem_image, mem_univ, true_and, S2]
    constructor
    · rintro ⟨⟨A, hAS1, rfl⟩, hM3⟩
      have hATs : A ∈ Ts := mem_filter.2 ⟨hAS1, by rwa [card_map] at hM3⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hTs_sub hATs)
      refine ⟨pairPermCube pIdx fl i, ?_, ?_⟩
      · rw [maskImg_bit pIdx fl m hm_lt, List.any_eq_true]
        refine ⟨i, by fin_cases i <;> simp, ?_⟩
        rw [(hm_bit i).2 hATs]; simp
      · rw [hmap_eq_img]; exact (pairPermCube_eq pIdx fl i).symm
    · rintro ⟨j, hj, rfl⟩
      rw [maskImg_bit pIdx fl m hm_lt, List.any_eq_true] at hj
      obtain ⟨i, -, hi_and⟩ := hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hi_and
      have hTi : transTripleAt i ∈ Ts := (hm_bit i).1 (by simp [hi_and.1])
      refine ⟨⟨transTripleAt i, (mem_filter.1 hTi).1, ?_⟩, ?_⟩
      · rw [hmap_eq_img, pairPermCube_eq pIdx fl i, hi_and.2]
      · rw [← hi_and.2, ← pairPermCube_eq pIdx fl i, ← hmap_eq_img, card_map]
        exact (mem_filter.1 hTi).2
  have hcard23 : ∀ M ∈ S2, M.card = 2 ∨ M.card = 3 := fun M hM => by
    have h1 := hS2.size_ge M hM
    have h2 := card_le_three_of_pairs hS2 h01S2 h23S2 h45S2 hM
    omega
  -- Nu de 6 canonieke bitmaskers van isCanonMask (maskImg pIdx fl m)!
  unfold isCanonMask at hcanon
  simp only [Bool.or_eq_true, beq_iff_eq] at hcanon
  rcases hcanon with ((((hk0 | hk1) | hk2) | hk3) | hk4) | hk5
  · -- Mask 0: K₆!
    have hall2 : ∀ M ∈ S2, M.card = 2 := by
      intro M hM
      rcases hcard23 M hM with h | h
      · exact h
      · have hmem : M ∈ setOfMask 0 := hk0 ▸ hTs2_eq ▸ mem_filter.2 ⟨hM, h⟩
        rw [setOfMask_0] at hmem; exact absurd hmem (notMem_empty M)
    exact k6_r3_six_colorable hall2 anc2 hdisj2
  · -- Mask 1: unieke 3-lijn {0,2,4} -> transporteer naar {0,1,2} met k₀ = {{0,3},{1,4},{2,5}}!
    have hk1' : S2.filter (fun M => M.card = 3) = {{0, 2, 4}} := by rw [hTs2_eq, hk1, setOfMask_1]
    let σ : Equiv.Perm (Fin 6) :=
      perm6L [0, 3, 1, 4, 2, 5] [0, 2, 4, 1, 3, 5] (by decide) (by decide)
    refine six_col5_of_perm anc2 σ ?_
    have hT024 : ({0, 2, 4} : Finset (Fin 6)) ∈ S2 :=
      (mem_filter.1 (hk1' ▸ mem_singleton_self _)).1
    refine sp6_unique_triple_r3_colorable (ls6_map_equiv hS2 σ)
      (mem_image.2 ⟨{0, 2, 4}, hT024, by decide⟩) ?_ _ (anc5_disj_perm anc2 hdisj2 σ)
      (mem_image.2 ⟨{0, 1}, h01S2, by decide⟩)
      (mem_image.2 ⟨{2, 3}, h23S2, by decide⟩)
      (mem_image.2 ⟨{4, 5}, h45S2, by decide⟩)
      (by have h : ({0, 3} : Finset (Fin 6)).map σ.symm.toEmbedding = {0, 1} := by decide
          rw [h]; exact ha01_2)
      (by have h : ({1, 4} : Finset (Fin 6)).map σ.symm.toEmbedding = {2, 3} := by decide
          rw [h]; exact ha23_2)
      (by have h : ({2, 5} : Finset (Fin 6)).map σ.symm.toEmbedding = {4, 5} := by decide
          rw [h]; exact ha45_2)
    intro M' hM' hne
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]
    rcases hcard23 M hM with h | h
    · exact h
    · have hmem : M ∈ ({({0, 2, 4} : Finset (Fin 6))} : Finset _) := hk1' ▸ mem_filter.2 ⟨hM, h⟩
      rw [mem_singleton.1 hmem] at hne
      exact absurd (by decide : ({0, 2, 4} : Finset (Fin 6)).map σ.toEmbedding = {0, 1, 2}) hne
  · -- Mask 129: twee disjuncte 3-lijnen {0,2,4}, {1,3,5}!
    have hk2' : S2.filter (fun M => M.card = 3) = {{0, 2, 4}, {1, 3, 5}} := by rw [hTs2_eq, hk2, setOfMask_129]
    let σ : Equiv.Perm (Fin 6) :=
      perm6L [0, 3, 1, 4, 2, 5] [0, 2, 4, 1, 3, 5] (by decide) (by decide)
    refine six_col5_of_perm anc2 σ ?_
    have hT1 : ({0, 2, 4} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk2']; simp)).1
    have hT2 : ({1, 3, 5} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk2']; simp)).1
    exact sp6_two_disj_triples_r3_colorable (ls6_map_equiv hS2 σ)
      (mem_image.2 ⟨{0, 2, 4}, hT1, by decide⟩)
      (mem_image.2 ⟨{1, 3, 5}, hT2, by decide⟩)
      _ (anc5_disj_perm anc2 hdisj2 σ)
      (mem_image.2 ⟨{0, 1}, h01S2, by decide⟩)
      (mem_image.2 ⟨{2, 3}, h23S2, by decide⟩)
      (mem_image.2 ⟨{4, 5}, h45S2, by decide⟩)
      (by have h : ({0, 3} : Finset (Fin 6)).map σ.symm.toEmbedding = {0, 1} := by decide
          rw [h]; exact ha01_2)
      (by have h : ({1, 4} : Finset (Fin 6)).map σ.symm.toEmbedding = {2, 3} := by decide
          rw [h]; exact ha23_2)
      (by have h : ({2, 5} : Finset (Fin 6)).map σ.symm.toEmbedding = {4, 5} := by decide
          rw [h]; exact ha45_2)
  · -- Mask 65: twee snijdende 3-lijnen {0,2,4}, {0,3,5}!
    have hk3' : S2.filter (fun M => M.card = 3) = {{0, 2, 4}, {0, 3, 5}} := by rw [hTs2_eq, hk3, setOfMask_65]
    let σ : Equiv.Perm (Fin 6) :=
      perm6L [0, 5, 1, 3, 2, 4] [0, 2, 4, 3, 5, 1] (by decide) (by decide)
    refine six_col5_of_perm anc2 σ ?_
    have hT1 : ({0, 2, 4} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk3']; simp)).1
    have hT2 : ({0, 3, 5} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk3']; simp)).1
    refine sp6_two_inter_triples_r3_colorable (ls6_map_equiv hS2 σ)
      (mem_image.2 ⟨{0, 2, 4}, hT1, by decide⟩)
      (mem_image.2 ⟨{0, 3, 5}, hT2, by decide⟩) ?_ _ (anc5_disj_perm anc2 hdisj2 σ)
      (mem_image.2 ⟨{0, 1}, h01S2, by decide⟩)
      (mem_image.2 ⟨{2, 3}, h23S2, by decide⟩)
      (mem_image.2 ⟨{4, 5}, h45S2, by decide⟩)
      (by have h : ({0, 5} : Finset (Fin 6)).map σ.symm.toEmbedding = {0, 1} := by decide
          rw [h]; exact ha01_2)
      (by have h : ({1, 3} : Finset (Fin 6)).map σ.symm.toEmbedding = {2, 3} := by decide
          rw [h]; exact ha23_2)
      (by have h : ({2, 4} : Finset (Fin 6)).map σ.symm.toEmbedding = {4, 5} := by decide
          rw [h]; exact ha45_2)
    intro M' hM' hne1 hne2
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]
    rcases hcard23 M hM with h | h
    · exact h
    · have hmem : M ∈ ({({0, 2, 4} : Finset (Fin 6)), {0, 3, 5}} : Finset _) := hk3' ▸ mem_filter.2 ⟨hM, h⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd (by decide : ({0, 2, 4} : Finset (Fin 6)).map σ.toEmbedding = {0, 1, 2}) hne1
      · exact absurd (by decide : ({0, 3, 5} : Finset (Fin 6)).map σ.toEmbedding = {0, 3, 4}) hne2
  · -- Mask 97: drie snijdende 3-lijnen {0,2,4}, {0,3,5}, {1,2,5}!
    have hk4' : S2.filter (fun M => M.card = 3) = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}} := by
      rw [hTs2_eq, hk4, setOfMask_97]
    let σ : Equiv.Perm (Fin 6) :=
      perm6L [0, 5, 1, 4, 2, 3] [0, 2, 4, 5, 3, 1] (by decide) (by decide)
    refine six_col5_of_perm anc2 σ ?_
    have hT1 : ({0, 2, 4} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk4']; simp)).1
    have hT2 : ({0, 3, 5} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk4']; simp)).1
    have hT3 : ({1, 2, 5} : Finset (Fin 6)) ∈ S2 := (mem_filter.1 (by rw [hk4']; simp)).1
    refine sp6_three_inter_triples_r3_colorable (ls6_map_equiv hS2 σ)
      (mem_image.2 ⟨{0, 2, 4}, hT1, by decide⟩)
      (mem_image.2 ⟨{0, 3, 5}, hT2, by decide⟩)
      (mem_image.2 ⟨{1, 2, 5}, hT3, by decide⟩) ?_ _ (anc5_disj_perm anc2 hdisj2 σ)
      (mem_image.2 ⟨{0, 1}, h01S2, by decide⟩)
      (mem_image.2 ⟨{2, 3}, h23S2, by decide⟩)
      (mem_image.2 ⟨{4, 5}, h45S2, by decide⟩)
      (by have h : ({0, 5} : Finset (Fin 6)).map σ.symm.toEmbedding = {0, 1} := by decide
          rw [h]; exact ha01_2)
      (by have h : ({1, 4} : Finset (Fin 6)).map σ.symm.toEmbedding = {2, 3} := by decide
          rw [h]; exact ha23_2)
      (by have h : ({2, 3} : Finset (Fin 6)).map σ.symm.toEmbedding = {4, 5} := by decide
          rw [h]; exact ha45_2)
    intro M' hM' hne1 hne2 hne3
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hM'
    rw [card_map]
    rcases hcard23 M hM with h | h
    · exact h
    · have hmem : M ∈ ({({0, 2, 4} : Finset (Fin 6)), {0, 3, 5}, {1, 2, 5}} : Finset _) :=
        hk4' ▸ mem_filter.2 ⟨hM, h⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd (by decide : ({0, 2, 4} : Finset (Fin 6)).map σ.toEmbedding = {0, 1, 2}) hne1
      · exact absurd (by decide : ({0, 3, 5} : Finset (Fin 6)).map σ.toEmbedding = {0, 3, 4}) hne2
      · exact absurd (by decide : ({1, 2, 5} : Finset (Fin 6)).map σ.toEmbedding = {1, 3, 5}) hne3
  · -- Mask 105: 4 snijdende 3-lijnen + 3 paren op k₀ -> exact IsPaschK7!
    have hk5' : S2.filter (fun M => M.card = 3) = {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} := by
      rw [hTs2_eq, hk5, setOfMask_105]
    exfalso
    apply hnotP2
    have h4t : (S2.filter (fun M => M.card = 3)).card = 4 := by rw [hk5']; decide
    have h2eq : S2.filter (fun M => M.card = 2) = {{0, 1}, {2, 3}, {4, 5}} := by
      ext M
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hMS, hM2⟩
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hM2
        have hTmem : ∀ A ∈ ({({0, 2, 4} : Finset (Fin 6)), {0, 3, 5}, {1, 2, 5}, {1, 3, 4}} : Finset _),
            A ∈ S2 := fun A hA => (mem_filter.1 (hk5' ▸ hA)).1
        have hnot : ∀ A ∈ S2, A.card = 3 → ¬ ({u, v} ⊆ A) := fun A hAS hA3 hsub => by
          have heq := ls6_eq hS2 hMS hAS huv (by simp) (by simp) (hsub (by simp)) (hsub (by simp))
          rw [heq] at hM2; omega
        have hdec : ∀ x y : Fin 6, x ≠ y →
            ¬ ({x, y} ⊆ ({0, 2, 4} : Finset (Fin 6))) →
            ¬ ({x, y} ⊆ ({0, 3, 5} : Finset (Fin 6))) →
            ¬ ({x, y} ⊆ ({1, 2, 5} : Finset (Fin 6))) →
            ¬ ({x, y} ⊆ ({1, 3, 4} : Finset (Fin 6))) →
            ({x, y} : Finset (Fin 6)) = {0, 1} ∨ ({x, y} : Finset (Fin 6)) = {2, 3} ∨
            ({x, y} : Finset (Fin 6)) = {4, 5} := by decide
        exact hdec u v huv
          (hnot _ (hTmem _ (by simp)) (by decide))
          (hnot _ (hTmem _ (by simp)) (by decide))
          (hnot _ (hTmem _ (by simp)) (by decide))
          (hnot _ (hTmem _ (by simp)) (by decide))
      · rintro (rfl | rfl | rfl)
        · exact ⟨h01S2, by decide⟩
        · exact ⟨h23S2, by decide⟩
        · exact ⟨h45S2, by decide⟩
    refine ⟨k₀, by rw [h2eq]; decide, h4t, ?_⟩
    intro M hMS hM2
    have hmem : M ∈ ({({0, 1} : Finset (Fin 6)), {2, 3}, {4, 5}} : Finset _) :=
      h2eq ▸ mem_filter.2 ⟨hMS, hM2⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ha01_2
    · exact ha23_2
    · exact ha45_2


end EFL13Rank5
