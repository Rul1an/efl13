module
public import EFL13.R6.KPosS6Ge2
@[expose] public section

/-!
# Canonieke 1-factorisatie van `K₆` voor `|S₆| = 1, u = 1` zonder buiten-2-matching (`K6OneFact`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Bewijst `k6_onefact_colorable`: als `H_Y = K₆`, `S6 F L = {x0}`, `u F L = 1` en `Out(H_Y)` geen
2-matching bevat, dan completeert `Used` (5 ankers) uniek tot een 1-factorisatie van `K₆`, die
isomorf is met de canonieke 1-factorisatie op `Fin 6` en gekleurd wordt door één expliciete
`Fin 6`-kleurtabel (`k6OneFactCol`, gecontroleerd met `by decide`).
-/

namespace EFL13Rank6
open Finset LL EFL13C9Census EFL13K0Census EFL13C1Census

private def k6OneFactCol : Fin 6 → Fin 6 → Fin 13
  | 0, 1 => 12 | 1, 0 => 12 | 2, 5 => 1  | 5, 2 => 1  | 3, 4 => 2  | 4, 3 => 2
  | 0, 2 => 3  | 2, 0 => 3  | 1, 3 => 4  | 3, 1 => 4  | 4, 5 => 6  | 5, 4 => 6
  | 0, 3 => 5  | 3, 0 => 5  | 2, 4 => 12 | 4, 2 => 12 | 1, 5 => 2  | 5, 1 => 2
  | 0, 4 => 1  | 4, 0 => 1  | 3, 5 => 12 | 5, 3 => 12 | 1, 2 => 5  | 2, 1 => 5
  | 0, 5 => 4  | 5, 0 => 4  | 1, 4 => 3  | 4, 1 => 3  | 2, 3 => 7  | 3, 2 => 7
  | _, _ => 0

private def k6OneFactId : Fin 6 → Fin 6 → Fin 5
  | 0, 1 => 0 | 1, 0 => 0 | 2, 5 => 0 | 5, 2 => 0 | 3, 4 => 0 | 4, 3 => 0
  | 0, 2 => 1 | 2, 0 => 1 | 1, 3 => 1 | 3, 1 => 1 | 4, 5 => 1 | 5, 4 => 1
  | 0, 3 => 2 | 3, 0 => 2 | 2, 4 => 2 | 4, 2 => 2 | 1, 5 => 2 | 5, 1 => 2
  | 0, 4 => 3 | 4, 0 => 3 | 3, 5 => 3 | 5, 3 => 3 | 1, 2 => 3 | 2, 1 => 3
  | 0, 5 => 4 | 5, 0 => 4 | 1, 4 => 4 | 4, 1 => 4 | 2, 3 => 4 | 3, 2 => 4
  | _, _ => 0

private theorem k6OneFactCol_symm : ∀ u v : Fin 6, k6OneFactCol u v = k6OneFactCol v u := by decide
private theorem k6OneFactCol_proper_vert :
    ∀ p u v : Fin 6, p ≠ u → p ≠ v → u ≠ v → k6OneFactCol p u ≠ k6OneFactCol p v := by decide
private theorem k6OneFactCol_proper_fact :
    ∀ u1 v1 u2 v2 : Fin 6, u1 ≠ v1 → u2 ≠ v2 →
      ({u1, v1} : Finset (Fin 6)) ≠ {u2, v2} →
      k6OneFactId u1 v1 = k6OneFactId u2 v2 →
      k6OneFactCol u1 v1 ≠ k6OneFactCol u2 v2 := by decide
private theorem k6OneFactCol_ne_zero : ∀ u v : Fin 6, u ≠ v → k6OneFactCol u v ≠ 0 := by decide
private theorem k6OneFactCol_copy_avoid :
    ∀ u v : Fin 6, u ≠ v →
      1 ≤ (k6OneFactCol u v).val → (k6OneFactCol u v).val ≤ 5 →
      (k6OneFactCol u v).val ≠ u.val ∧ (k6OneFactCol u v).val ≠ v.val := by decide
private theorem k6OneFactCol_gamma_cov :
    ∀ u : Fin 6, ∃ v : Fin 6, u ≠ v ∧ k6OneFactCol u v = 12 := by decide
private theorem k6OneFactCol_fact_two_copies :
    ∀ f : Fin 5, ∃ u1 v1 u2 v2 : Fin 6,
      u1 ≠ v1 ∧ u2 ≠ v2 ∧ ({u1, v1} : Finset (Fin 6)) ≠ {u2, v2} ∧
      k6OneFactId u1 v1 = f ∧ k6OneFactId u2 v2 = f ∧
      1 ≤ (k6OneFactCol u1 v1).val ∧ (k6OneFactCol u1 v1).val ≤ 5 ∧
      1 ≤ (k6OneFactCol u2 v2).val ∧ (k6OneFactCol u2 v2).val ≤ 5 ∧
      k6OneFactCol u1 v1 ≠ k6OneFactCol u2 v2 := by decide

private theorem k6OneFactId_card3 (f : Fin 5) :
    (univ.filter (fun e : Finset (Fin 6) => e.card = 2 ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ k6OneFactId u v = f)).card = 3 := by
  fin_cases f <;> decide

private theorem fin6_distinct_of_univ (p1 p2 p3 p4 p5 p6 : Fin 6)
    (h : ({p1, p2, p3, p4, p5, p6} : Finset (Fin 6)) = univ) :
    p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p1 ≠ p6 ∧
    p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p2 ≠ p6 ∧
    p3 ≠ p4 ∧ p3 ≠ p5 ∧ p3 ≠ p6 ∧ p4 ≠ p5 ∧ p4 ≠ p6 ∧ p5 ≠ p6 := by
  have hcard : ({p1, p2, p3, p4, p5, p6} : Finset (Fin 6)).card = 6 := by rw [h]; decide
  have hle2 : ({p5, p6} : Finset (Fin 6)).card ≤ 2 := (card_insert_le p5 {p6}).trans (by simp)
  have h1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset (Fin 6)) := fun hm => by
    rw [insert_eq_of_mem hm] at hcard
    have := (card_insert_le p2 _).trans (Nat.add_le_add_right ((card_insert_le p3 _).trans
      (Nat.add_le_add_right ((card_insert_le p4 _).trans (Nat.add_le_add_right hle2 1)) 1)) 1)
    omega
  rw [card_insert_of_notMem h1] at hcard
  have h2 : p2 ∉ ({p3, p4, p5, p6} : Finset (Fin 6)) := fun hm => by
    rw [insert_eq_of_mem hm] at hcard
    have := (card_insert_le p3 _).trans (Nat.add_le_add_right ((card_insert_le p4 _).trans
      (Nat.add_le_add_right hle2 1)) 1)
    omega
  rw [card_insert_of_notMem h2] at hcard
  have h3 : p3 ∉ ({p4, p5, p6} : Finset (Fin 6)) := fun hm => by
    rw [insert_eq_of_mem hm] at hcard
    have := (card_insert_le p4 _).trans (Nat.add_le_add_right hle2 1)
    omega
  rw [card_insert_of_notMem h3] at hcard
  have h4 : p4 ∉ ({p5, p6} : Finset (Fin 6)) := fun hm => by
    rw [insert_eq_of_mem hm] at hcard
    omega
  rw [card_insert_of_notMem h4] at hcard
  have h5 : p5 ≠ p6 := fun hm => by rw [hm, pair_eq_singleton] at hcard; simp at hcard
  simp only [mem_insert, mem_singleton, not_or] at h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2, h5⟩

/-- Elke 1-factorisatie van `K₆` op een 6-verzameling `Y` is isomorf met `k6OneFactId` met wortel `y0 ↦ 0`. -/
private theorem exists_onefact_iso {Y : Finset P} (hY6 : Y.card = 6) (y0 : P) (hy0 : y0 ∈ Y)
    (fid : P → P → Fin 5)
    (hfid_symm : ∀ u ∈ Y, ∀ v ∈ Y, fid u v = fid v u)
    (hfid_inj : ∀ p ∈ Y, ∀ u ∈ Y, ∀ v ∈ Y, p ≠ u → p ≠ v → u ≠ v → fid p u ≠ fid p v) :
    ∃ idx : P → Fin 6,
      idx y0 = 0 ∧
      (∀ u ∈ Y, ∀ v ∈ Y, idx u = idx v → u = v) ∧
      (∀ k : Fin 6, ∃ u ∈ Y, idx u = k) ∧
      (∀ u1 ∈ Y, ∀ v1 ∈ Y, ∀ u2 ∈ Y, ∀ v2 ∈ Y, u1 ≠ v1 → u2 ≠ v2 →
        fid u1 v1 = fid u2 v2 → k6OneFactId (idx u1) (idx v1) = k6OneFactId (idx u2) (idx v2)) := by
  classical
  have hpartner : ∀ p ∈ Y, ∀ f : Fin 5, ∃ q ∈ Y.erase p, fid p q = f := by
    intro p hp f
    have himg : ((Y.erase p).image (fid p)).card = 5 := by
      rw [card_image_of_injOn, card_erase_of_mem hp, hY6]
      intro u hu v hv hEq; by_contra hne
      exact hfid_inj p hp u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
        (ne_of_mem_erase hu).symm (ne_of_mem_erase hv).symm hne hEq
    have hEqU : (Y.erase p).image (fid p) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [himg, card_univ, Fintype.card_fin])
    obtain ⟨q, hq, hfq⟩ := mem_image.1 (hEqU ▸ mem_univ f)
    exact ⟨q, hq, hfq⟩
  have huniq : ∀ p ∈ Y, ∀ q1 ∈ Y, ∀ q2 ∈ Y, p ≠ q1 → p ≠ q2 → fid p q1 = fid p q2 → q1 = q2 := by
    intro p hp q1 hq1 q2 hq2 h1 h2 hEq; by_contra hne; exact hfid_inj p hp q1 hq1 q2 hq2 h1 h2 hne hEq
  obtain ⟨v1, hv1e⟩ := card_pos.1 (by rw [card_erase_of_mem hy0, hY6]; omega : 0 < (Y.erase y0).card)
  have hv1 : v1 ∈ Y := mem_of_mem_erase hv1e
  have h01 : y0 ≠ v1 := (ne_of_mem_erase hv1e).symm
  let f0 : Fin 5 := fid y0 v1
  let R : Finset P := (Y.erase y0).erase v1
  have hR4 : R.card = 4 := by rw [card_erase_of_mem hv1e, card_erase_of_mem hy0, hY6]
  have hR_sub : R ⊆ Y := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨a, haR⟩ := card_pos.1 (by omega : 0 < R.card)
  have haY : a ∈ Y := hR_sub haR
  obtain ⟨b, hbe, hfab⟩ := hpartner a haY f0
  have hbY : b ∈ Y := mem_of_mem_erase hbe
  have hab : a ≠ b := (ne_of_mem_erase hbe).symm
  have hbR : b ∈ R := by
    refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hbY⟩⟩
    · intro h
      have hfab' : fid v1 a = f0 := (hfid_symm v1 hv1 a haY).trans (h ▸ hfab)
      have := huniq v1 hv1 y0 hy0 a haY h01.symm (ne_of_mem_erase haR).symm ((hfid_symm v1 hv1 y0 hy0).trans hfab'.symm)
      exact (ne_of_mem_erase (mem_of_mem_erase haR)) this.symm
    · intro h
      have hfab' : fid y0 a = f0 := (hfid_symm y0 hy0 a haY).trans (h ▸ hfab)
      have := huniq y0 hy0 v1 hv1 a haY h01 (ne_of_mem_erase (mem_of_mem_erase haR)).symm hfab'.symm
      exact (ne_of_mem_erase haR) this.symm
  have hR2c : ((R.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hbR⟩), card_erase_of_mem haR, hR4]
  obtain ⟨c0, d0, hcd0, hR2eq⟩ := card_eq_two.1 hR2c
  have hc0R : c0 ∈ R := mem_of_mem_erase (mem_of_mem_erase (hR2eq ▸ mem_insert_self _ _))
  have hd0R : d0 ∈ R := mem_of_mem_erase (mem_of_mem_erase (hR2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
  have hc0Y : c0 ∈ Y := hR_sub hc0R
  have hd0Y : d0 ∈ Y := hR_sub hd0R
  let fa : Fin 5 := fid y0 a
  have h0a : y0 ≠ a := (ne_of_mem_erase (mem_of_mem_erase haR)).symm
  have h0b : y0 ≠ b := (ne_of_mem_erase (mem_of_mem_erase hbR)).symm
  have h0c0 : y0 ≠ c0 := (ne_of_mem_erase (mem_of_mem_erase hc0R)).symm
  have h0d0 : y0 ≠ d0 := (ne_of_mem_erase (mem_of_mem_erase hd0R)).symm
  have h1a : v1 ≠ a := (ne_of_mem_erase haR).symm
  have h1b : v1 ≠ b := (ne_of_mem_erase hbR).symm
  have h1c0 : v1 ≠ c0 := (ne_of_mem_erase hc0R).symm
  have h1d0 : v1 ≠ d0 := (ne_of_mem_erase hd0R).symm
  have hac0 : a ≠ c0 := (ne_of_mem_erase (mem_of_mem_erase (hR2eq ▸ mem_insert_self _ _))).symm
  have had0 : a ≠ d0 := (ne_of_mem_erase (mem_of_mem_erase (hR2eq ▸ mem_insert_of_mem (mem_singleton_self _)))).symm
  have hbc0 : b ≠ c0 := (ne_of_mem_erase (hR2eq ▸ mem_insert_self _ _)).symm
  have hbd0 : b ≠ d0 := (ne_of_mem_erase (hR2eq ▸ mem_insert_of_mem (mem_singleton_self _))).symm
  have hY_eq6 : Y = {y0, v1, a, b, c0, d0} := by
    have hR_eq : R = {a, b, c0, d0} := by
      rw [← insert_erase haR, ← insert_erase (mem_erase.2 ⟨hab.symm, hbR⟩), hR2eq]
    rw [← insert_erase hy0, ← insert_erase hv1e]; exact congrArg (insert y0) (congrArg (insert v1) hR_eq)
  have hf0_cd0 : fid c0 d0 = f0 := by
    obtain ⟨q, hqe, hfq⟩ := hpartner c0 hc0Y f0
    have hq6 : q ∈ ({y0, v1, a, b, c0, d0} : Finset P) := hY_eq6 ▸ mem_of_mem_erase hqe
    rcases mem_insert.1 hq6 with hq | hq6
    · rw [hq] at hfq; exact absurd (huniq y0 hy0 v1 hv1 c0 hc0Y h01 h0c0 ((hfid_symm c0 hc0Y y0 hy0).symm.trans hfq).symm) h1c0
    rcases mem_insert.1 hq6 with hq | hq6
    · rw [hq] at hfq; exact absurd (huniq v1 hv1 y0 hy0 c0 hc0Y h01.symm h1c0
        ((hfid_symm v1 hv1 y0 hy0).trans ((hfid_symm c0 hc0Y v1 hv1).symm.trans hfq).symm)) h0c0
    rcases mem_insert.1 hq6 with hq | hq6
    · rw [hq] at hfq; exact absurd (huniq a haY b hbY c0 hc0Y hab hac0 (hfab.trans ((hfid_symm c0 hc0Y a haY).symm.trans hfq).symm)) hbc0
    rcases mem_insert.1 hq6 with hq | hq6
    · rw [hq] at hfq; exact absurd (huniq b hbY a haY c0 hc0Y hab.symm hbc0
        ((hfid_symm b hbY a haY).trans (hfab.trans ((hfid_symm c0 hc0Y b hbY).symm.trans hfq).symm))) hac0
    rcases mem_insert.1 hq6 with hq | hq6
    · exact absurd hq (ne_of_mem_erase hqe)
    · rw [mem_singleton.1 hq6] at hfq; exact hfq
  have hfa_ne_f0 : fa ≠ f0 := fun h => h1a (huniq y0 hy0 v1 hv1 a haY h01 h0a h.symm)
  obtain ⟨q1, hq1e, hfq1⟩ := hpartner v1 hv1 fa
  have hq1_cd : q1 = c0 ∨ q1 = d0 := by
    have hq16 : q1 ∈ ({y0, v1, a, b, c0, d0} : Finset P) := hY_eq6 ▸ mem_of_mem_erase hq1e
    rcases mem_insert.1 hq16 with h | hq16
    · exfalso; rw [h] at hfq1; exact hfa_ne_f0 (hfq1.symm.trans (hfid_symm v1 hv1 y0 hy0))
    rcases mem_insert.1 hq16 with h | hq16
    · exact absurd h (ne_of_mem_erase hq1e)
    rcases mem_insert.1 hq16 with h | hq16
    · exfalso; rw [h] at hfq1
      exact h01 (huniq a haY y0 hy0 v1 hv1 h0a.symm h1a.symm
        ((hfid_symm a haY y0 hy0).trans (hfq1.symm.trans (hfid_symm v1 hv1 a haY))))
    rcases mem_insert.1 hq16 with h | hq16
    · exfalso; rw [h] at hfq1
      obtain ⟨r, hre, hfr⟩ := hpartner c0 hc0Y fa
      have hr6 : r ∈ ({y0, v1, a, b, c0, d0} : Finset P) := hY_eq6 ▸ mem_of_mem_erase hre
      rcases mem_insert.1 hr6 with hr | hr6
      · rw [hr] at hfr; exact hac0 (huniq y0 hy0 a haY c0 hc0Y h0a h0c0 ((hfid_symm c0 hc0Y y0 hy0).symm.trans hfr).symm)
      rcases mem_insert.1 hr6 with hr | hr6
      · rw [hr] at hfr; exact hbc0 (huniq v1 hv1 b hbY c0 hc0Y h1b h1c0 (hfq1.trans ((hfid_symm c0 hc0Y v1 hv1).symm.trans hfr).symm))
      rcases mem_insert.1 hr6 with hr | hr6
      · rw [hr] at hfr; exact h0c0 (huniq a haY y0 hy0 c0 hc0Y h0a.symm hac0 ((hfid_symm a haY y0 hy0).trans ((hfid_symm c0 hc0Y a haY).symm.trans hfr).symm))
      rcases mem_insert.1 hr6 with hr | hr6
      · rw [hr] at hfr; exact h1c0 (huniq b hbY v1 hv1 c0 hc0Y h1b.symm hbc0 ((hfid_symm b hbY v1 hv1).trans (hfq1.trans ((hfid_symm c0 hc0Y b hbY).symm.trans hfr).symm)))
      rcases mem_insert.1 hr6 with hr | hr6
      · exact (ne_of_mem_erase hre) hr
      · rw [mem_singleton.1 hr6] at hfr; exact hfa_ne_f0 (hfr.symm.trans hf0_cd0)
    rcases mem_insert.1 hq16 with h | hq16
    · exact Or.inl h
    · exact Or.inr (mem_singleton.1 hq16)
  have hex_cd : ∃ c d : P, (c = c0 ∧ d = d0 ∨ c = d0 ∧ d = c0) ∧ fid v1 c = fa := by
    rcases hq1_cd with hq | hq
    · exact ⟨c0, d0, Or.inl ⟨rfl, rfl⟩, hq ▸ hfq1⟩
    · exact ⟨d0, c0, Or.inr ⟨rfl, rfl⟩, hq ▸ hfq1⟩
  obtain ⟨c, d, hcd_or, hf1c⟩ := hex_cd
  have hcY : c ∈ Y := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hdY : d ∈ Y := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hcd : c ≠ d := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcd0; exact hcd0.symm
  have h0c : y0 ≠ c := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h0d : y0 ≠ d := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h1c : v1 ≠ c := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have h1d : v1 ≠ d := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hac : a ≠ c := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have had : a ≠ d := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbc : b ≠ c := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbd : b ≠ d := by rcases hcd_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hfcd0 : fid c d = f0 := by
    rcases hcd_or with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [hc, hd]; exact hf0_cd0
    · rw [hc, hd]; exact (hfid_symm d0 hd0Y c0 hc0Y).trans hf0_cd0
  let v : Fin 6 → P
    | 0 => y0 | 1 => v1 | 2 => a | 3 => c | 4 => d | 5 => b
  have hv_mem : ∀ i : Fin 6, v i ∈ Y := fun i => by fin_cases i <;> assumption
  have hv_inj : Function.Injective v := fun i j h => by
    fin_cases i <;> fin_cases j <;> dsimp [v] at h <;>
      first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)
  have hY_img : (univ : Finset (Fin 6)).image v = Y :=
    eq_of_subset_of_card_le (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact hv_mem i)
      (by rw [card_image_of_injective _ hv_inj, card_univ, Fintype.card_fin, hY6])
  have hthird : ∀ (p1 p2 p3 p4 p5 p6 : Fin 6),
      ({p1, p2, p3, p4, p5, p6} : Finset (Fin 6)) = univ →
      fid (v p1) (v p2) = fid (v p3) (v p4) →
      fid (v p5) (v p6) = fid (v p1) (v p2) := by
    intro p1 p2 p3 p4 p5 p6 huniv h1234
    have hnd : ∀ x y : Fin 6, x ≠ y → v x ≠ v y := fun x y hxy h => hxy (hv_inj h)
    obtain ⟨h12, _, _, h15, _, _, _, h25, _, h34, h35, _, h45, _, _⟩ :=
      fin6_distinct_of_univ p1 p2 p3 p4 p5 p6 huniv
    obtain ⟨q, hqe, hfq⟩ := hpartner (v p5) (hv_mem p5) (fid (v p1) (v p2))
    obtain ⟨k, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ mem_of_mem_erase hqe)
    have hkp5 : k ≠ p5 := fun h => ne_of_mem_erase hqe (congrArg v h)
    have hk_or : k = p1 ∨ k = p2 ∨ k = p3 ∨ k = p4 ∨ k = p5 ∨ k = p6 := by
      have : k ∈ ({p1, p2, p3, p4, p5, p6} : Finset (Fin 6)) := huniv.symm ▸ mem_univ k
      simpa using this
    rcases hk_or with hk | hk | hk | hk | hk | hk
    · rw [hk] at hfq
      exact absurd (huniq (v p1) (hv_mem p1) (v p2) (hv_mem p2) (v p5) (hv_mem p5)
        (hnd _ _ h12) (hnd _ _ h15) ((hfid_symm _ (hv_mem p5) _ (hv_mem p1)).symm.trans hfq).symm) (hnd _ _ h25)
    · rw [hk] at hfq
      exact absurd (huniq (v p2) (hv_mem p2) (v p1) (hv_mem p1) (v p5) (hv_mem p5)
        (hnd _ _ h12.symm) (hnd _ _ h25) ((hfid_symm _ (hv_mem p2) _ (hv_mem p1)).trans ((hfid_symm _ (hv_mem p5) _ (hv_mem p2)).symm.trans hfq).symm)) (hnd _ _ h15)
    · rw [hk] at hfq
      exact absurd (huniq (v p3) (hv_mem p3) (v p4) (hv_mem p4) (v p5) (hv_mem p5)
        (hnd _ _ h34) (hnd _ _ h35) (h1234.symm.trans ((hfid_symm _ (hv_mem p5) _ (hv_mem p3)).symm.trans hfq).symm)) (hnd _ _ h45)
    · rw [hk] at hfq
      exact absurd (huniq (v p4) (hv_mem p4) (v p3) (hv_mem p3) (v p5) (hv_mem p5)
        (hnd _ _ h34.symm) (hnd _ _ h45) ((hfid_symm _ (hv_mem p4) _ (hv_mem p3)).trans (h1234.symm.trans ((hfid_symm _ (hv_mem p5) _ (hv_mem p4)).symm.trans hfq).symm))) (hnd _ _ h35)
    · exact absurd hk hkp5
    · rw [hk] at hfq; exact hfq
  have hF0_1 : fid (v 2) (v 5) = fid (v 0) (v 1) := hfab
  have hF0_2 : fid (v 3) (v 4) = fid (v 0) (v 1) := hfcd0
  have hF1_1 : fid (v 1) (v 3) = fid (v 0) (v 2) := hf1c
  have hF1_2 : fid (v 4) (v 5) = fid (v 0) (v 2) := hthird 0 2 1 3 4 5 (by decide) hF1_1.symm
  have hne : ∀ x y : Fin 6, x ≠ y → v x ≠ v y := fun x y hxy h => hxy (hv_inj h)
  have hneq : ∀ x y : Fin 6, x ≠ 0 → y ≠ 0 → x ≠ y → fid (v 0) (v x) ≠ fid (v 0) (v y) :=
    fun x y hx hy hxy => hfid_inj (v 0) (hv_mem 0) (v x) (hv_mem x) (v y) (hv_mem y)
      (hne 0 x hx.symm) (hne 0 y hy.symm) (hne x y hxy)
  have hF2_1 : fid (v 1) (v 5) = fid (v 0) (v 3) := by
    obtain ⟨q, hqe, hfq⟩ := hpartner (v 1) (hv_mem 1) (fid (v 0) (v 3))
    obtain ⟨k, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ mem_of_mem_erase hqe)
    fin_cases k
    · exact absurd ((hfid_symm _ (hv_mem 1) _ (hv_mem 0)).symm.trans hfq) (hneq 1 3 (by decide) (by decide) (by decide))
    · exact absurd rfl (ne_of_mem_erase hqe)
    · exact absurd (hF1_2.symm.trans (hthird 0 3 1 2 4 5 (by decide) hfq.symm)) (hneq 2 3 (by decide) (by decide) (by decide))
    · exact absurd (hF1_1.symm.trans hfq) (hneq 2 3 (by decide) (by decide) (by decide))
    · exact absurd (hF0_1.symm.trans (hthird 0 3 1 4 2 5 (by decide) hfq.symm)) (hneq 1 3 (by decide) (by decide) (by decide))
    · exact hfq
  have hF2_2 : fid (v 2) (v 4) = fid (v 0) (v 3) := hthird 0 3 1 5 2 4 (by decide) hF2_1.symm
  have hF3_1 : fid (v 1) (v 2) = fid (v 0) (v 4) := by
    obtain ⟨q, hqe, hfq⟩ := hpartner (v 1) (hv_mem 1) (fid (v 0) (v 4))
    obtain ⟨k, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ mem_of_mem_erase hqe)
    fin_cases k
    · exact absurd ((hfid_symm _ (hv_mem 1) _ (hv_mem 0)).symm.trans hfq) (hneq 1 4 (by decide) (by decide) (by decide))
    · exact absurd rfl (ne_of_mem_erase hqe)
    · exact hfq
    · exact absurd (hF1_1.symm.trans hfq) (hneq 2 4 (by decide) (by decide) (by decide))
    · exact absurd (huniq (v 4) (hv_mem 4) (v 0) (hv_mem 0) (v 1) (hv_mem 1)
        (hne 4 0 (by decide)) (hne 4 1 (by decide))
        ((hfid_symm _ (hv_mem 4) _ (hv_mem 0)).trans ((hfid_symm _ (hv_mem 1) _ (hv_mem 4)).symm.trans hfq).symm))
        (hne 0 1 (by decide))
    · exact absurd (hF2_1.symm.trans hfq) (hneq 3 4 (by decide) (by decide) (by decide))
  have hF3_2 : fid (v 3) (v 5) = fid (v 0) (v 4) := hthird 0 4 1 2 3 5 (by decide) hF3_1.symm
  have hF4_1 : fid (v 1) (v 4) = fid (v 0) (v 5) := by
    obtain ⟨q, hqe, hfq⟩ := hpartner (v 1) (hv_mem 1) (fid (v 0) (v 5))
    obtain ⟨k, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ mem_of_mem_erase hqe)
    fin_cases k
    · exact absurd ((hfid_symm _ (hv_mem 1) _ (hv_mem 0)).symm.trans hfq) (hneq 1 5 (by decide) (by decide) (by decide))
    · exact absurd rfl (ne_of_mem_erase hqe)
    · exact absurd (hF3_1.symm.trans hfq) (hneq 4 5 (by decide) (by decide) (by decide))
    · exact absurd (hF1_1.symm.trans hfq) (hneq 2 5 (by decide) (by decide) (by decide))
    · exact hfq
    · exact absurd (hF2_1.symm.trans hfq) (hneq 3 5 (by decide) (by decide) (by decide))
  have hF4_2 : fid (v 2) (v 3) = fid (v 0) (v 5) := hthird 0 5 1 4 2 3 (by decide) hF4_1.symm
  have hmap : ∀ i j : Fin 6, i ≠ j →
      fid (v i) (v j) = fid (v 0) (v ⟨(k6OneFactId i j).val + 1, by omega⟩) := by
    intro i j hij
    have hsym : ∀ x y : Fin 6, fid (v x) (v y) = fid (v y) (v x) :=
      fun x y => hfid_symm _ (hv_mem x) _ (hv_mem y)
    have hF0_1' := (hsym 5 2).trans hF0_1
    have hF0_2' := (hsym 4 3).trans hF0_2
    have hF1_1' := (hsym 3 1).trans hF1_1
    have hF1_2' := (hsym 5 4).trans hF1_2
    have hF2_1' := (hsym 5 1).trans hF2_1
    have hF2_2' := (hsym 4 2).trans hF2_2
    have hF3_1' := (hsym 2 1).trans hF3_1
    have hF3_2' := (hsym 5 3).trans hF3_2
    have hF4_1' := (hsym 4 1).trans hF4_1
    have hF4_2' := (hsym 3 2).trans hF4_2
    fin_cases i <;> fin_cases j <;> dsimp [k6OneFactId] <;> first
      | exact absurd rfl hij
      | rfl
      | exact hsym 1 0 | exact hsym 2 0 | exact hsym 3 0 | exact hsym 4 0 | exact hsym 5 0
      | exact hF0_1 | exact hF0_2 | exact hF1_1 | exact hF1_2
      | exact hF2_1 | exact hF2_2 | exact hF3_1 | exact hF3_2 | exact hF4_1 | exact hF4_2
      | exact hF0_1' | exact hF0_2' | exact hF1_1' | exact hF1_2'
      | exact hF2_1' | exact hF2_2' | exact hF3_1' | exact hF3_2' | exact hF4_1' | exact hF4_2'
  let idx (x : P) : Fin 6 :=
    if x = y0 then 0 else if x = v1 then 1 else if x = a then 2
    else if x = c then 3 else if x = d then 4 else 5
  have hidx_v : ∀ i : Fin 6, idx (v i) = i := by
    intro i; fin_cases i <;> simp [idx, v, h01.symm, h0a.symm, h0c.symm, h0d.symm, h0b.symm,
      h1a.symm, h1c.symm, h1d.symm, h1b.symm, hac.symm, had.symm, hab.symm, hcd.symm, hbc, hbd]
  have hsurj : ∀ k : Fin 6, ∃ u ∈ Y, idx u = k := fun k => ⟨v k, hv_mem k, hidx_v k⟩
  have hidx_inv : ∀ u ∈ Y, v (idx u) = u := fun u hu => by
    obtain ⟨k, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ hu); rw [hidx_v k]
  refine ⟨idx, hidx_v 0,
    fun u hu w hw hEq => by rw [← hidx_inv u hu, ← hidx_inv w hw, hEq],
    hsurj, ?_⟩
  intro u1 hu1 v1' hv1' u2 hu2 v2' hv2' hne1 hne2 hfidEq
  obtain ⟨i1, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ hu1)
  obtain ⟨j1, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ hv1')
  obtain ⟨i2, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ hu2)
  obtain ⟨j2, _, rfl⟩ := mem_image.1 (hY_img.symm ▸ hv2')
  rw [hidx_v, hidx_v, hidx_v, hidx_v]
  have hij1 : i1 ≠ j1 := fun h => hne1 (congrArg v h)
  have hij2 : i2 ≠ j2 := fun h => hne2 (congrArg v h)
  rw [hmap i1 j1 hij1, hmap i2 j2 hij2] at hfidEq
  have hne01 : v 0 ≠ v ⟨(k6OneFactId i1 j1).val + 1, by omega⟩ := fun h => by
    have h0 : (0 : Fin 6) = ⟨(k6OneFactId i1 j1).val + 1, by omega⟩ := hv_inj h
    have := congrArg Fin.val h0; dsimp at this; omega
  have hne02 : v 0 ≠ v ⟨(k6OneFactId i2 j2).val + 1, by omega⟩ := fun h => by
    have h0 : (0 : Fin 6) = ⟨(k6OneFactId i2 j2).val + 1, by omega⟩ := hv_inj h
    have := congrArg Fin.val h0; dsimp at this; omega
  have hEqV := huniq (v 0) (hv_mem 0) _ (hv_mem _) _ (hv_mem _) hne01 hne02 hfidEq
  have hEqFin := hv_inj hEqV
  exact Fin.ext (by have := congrArg Fin.val hEqFin; dsimp at this; omega)

/-- Kleurt een `|S₆| = 1, u = 1, K₆`-ruimte zodra de 5 gebruikte ankers een 1-factorisatie `fid`
induceren met wortel `y0` (waarop eventueel `o(y0) = 5` ligt). -/
private theorem k6_onefact_color_of_fid {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0}) (hu1 : u F L = 1) (hD6all : D6 F L = univ \ L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (fid : P → P → Fin 5)
    (ho5_only_y0 : ∀ y ∈ (univ \ L).erase x0, o F L y = 5 → y = y0)
    (hfid_symm : ∀ u ∈ (univ \ L).erase x0, ∀ v ∈ (univ \ L).erase x0, fid u v = fid v u)
    (hfid_inj : ∀ p ∈ (univ \ L).erase x0, ∀ u ∈ (univ \ L).erase x0, ∀ v ∈ (univ \ L).erase x0,
      p ≠ u → p ≠ v → u ≠ v → fid p u ≠ fid p v)
    (hfid_anc : ∀ a ∈ L, ∀ M ∈ thru (Anc F L) a, ∀ N ∈ thru (Anc F L) a,
      ∀ u1 ∈ (univ \ L).erase x0, ∀ v1 ∈ (univ \ L).erase x0, u1 ≠ v1 → M \ L = {u1, v1} →
      ∀ u2 ∈ (univ \ L).erase x0, ∀ v2 ∈ (univ \ L).erase x0, u2 ≠ v2 → N \ L = {u2, v2} →
      fid u1 v1 = fid u2 v2) :
    EFL13Completion.Colorable F := by
  classical
  have hx0S : x0 ∈ S6 F L := hS6eq ▸ mem_singleton_self x0
  let Y : Finset P := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let HY : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  have hAnc_HY : ∀ M ∈ Anc F L, M ∈ HY := fun M hMA => by
    have h2 := two_sdiff g (mem_union_left _ hMA)
    exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩,
      fun h => by rw [h, sdiff_self] at h2; simp at h2,
      fun z hz => mem_erase.2 ⟨fun h => s6_not_mem_anc g h6 hx0S hMA (h ▸ (mem_sdiff.1 hz).1),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
  have hHY_two : ∀ M ∈ HY, (M \ L).card = 2 := fun M hM => by
    obtain ⟨hMHp, hMne, hsub⟩ := mem_filter.1 hM
    have hge2 : 2 ≤ (M \ L).card := by
      rcases hp_cases hMHp with rfl | hA | hO
      · exact absurd rfl hMne
      · exact two_sdiff g (mem_union_left _ hA)
      · exact two_sdiff g (mem_union_right _ hO)
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
    exact d6_all_pairs g h6 (hD6all.symm ▸ mem_of_mem_erase (hsub hu)) hMHp hMne (mem_sdiff.1 hu).1
  have hpair_HY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ M ∈ HY, M \ L = {u, v} := fun u hu v hv huv => by
    have huX := mem_of_mem_erase hu; have hvX := mem_of_mem_erase hv
    obtain ⟨M, hMF, huM, hvM⟩ := g.complete u v huv
    have hMne : M ≠ L := fun h => (mem_sdiff.1 huX).2 (h ▸ huM)
    have hsub2 : ({u, v} : Finset P) ⊆ M \ L := fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_sdiff.2 ⟨huM, (mem_sdiff.1 huX).2⟩
      · rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hvM, (mem_sdiff.1 hvX).2⟩
    have hMHp : M ∈ Hp F L := mem_filter.2 ⟨hMF, Or.inr (by rw [← card_pair huv]; exact card_le_card hsub2)⟩
    have h2 := d6_all_pairs g h6 (hD6all.symm ▸ huX) hMHp hMne huM
    have hEq : M \ L = {u, v} := (eq_of_subset_of_card_le hsub2 (by rw [card_pair huv, h2])).symm
    refine ⟨M, mem_filter.2 ⟨hMHp, hMne, by
      rw [hEq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hu; rw [mem_singleton.1 hz]; exact hv⟩, hEq⟩
  let lineOf (u v : P) : Line :=
    if h : u ∈ Y ∧ v ∈ Y ∧ u ≠ v then Classical.choose (hpair_HY u h.1 v h.2.1 h.2.2) else ∅
  have hlineOf : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → lineOf u v ∈ HY ∧ lineOf u v \ L = {u, v} := fun u hu v hv huv => by
    simp only [lineOf, dite_eq_left (And.intro hu (And.intro hv huv))]; exact Classical.choose_spec (hpair_HY u hu v hv huv)
  have hlineOf_eq : ∀ M ∈ HY, ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → M \ L = {u, v} → M = lineOf u v := fun M hM u hu v hv huv hEq => by
    have hL' := hlineOf u hu v hv huv
    exact g.eq (mem_filter.1 (mem_filter.1 hM).1).1 (mem_filter.1 (mem_filter.1 hL'.1).1).1 huv
      (mem_sdiff.1 (hEq.symm ▸ mem_insert_self _ _)).1
      (mem_sdiff.1 (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_self _ _)).1
      (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  obtain ⟨idx, hidx0, hidx_inj, hidx_surj, hidx_fact⟩ :=
    exists_onefact_iso hY6 y0 hy0Y fid hfid_symm hfid_inj
  let c0 : Line → Fin 13 := fun M =>
    if M = L then 0
    else if h2 : (M \ L).card = 2 then
      match (M \ L).toList with
      | [u, v] =>
        if u = x0 then ⟨(idx v).val, by omega⟩
        else if v = x0 then ⟨(idx u).val, by omega⟩
        else k6OneFactCol (idx u) (idx v)
      | _ => 11
    else 11
  have hc0_pair_Y : ∀ M : Line, M ≠ L → ∀ u v : P, u ∈ Y → v ∈ Y → u ≠ v → M \ L = {u, v} →
      c0 M = k6OneFactCol (idx u) (idx v) := by
    intro M hMne u v hu hv huv hEq
    have hc2 : (M \ L).card = 2 := by rw [hEq, card_pair huv]
    have hux : u ≠ x0 := ne_of_mem_erase hu; have hvx : v ≠ x0 := ne_of_mem_erase hv
    simp only [c0, ite_eq_right hMne, dite_eq_left hc2]
    have hlen : (M \ L).toList.length = 2 := by rw [length_toList, hc2]
    match hl : (M \ L).toList with
    | [p, q] =>
      have hp : p ∈ ({u, v} : Finset P) := hEq ▸ mem_toList.1 (by rw [hl]; simp)
      have hq : q ∈ ({u, v} : Finset P) := hEq ▸ mem_toList.1 (by rw [hl]; simp)
      have hpq : p ≠ q := by have := hl ▸ nodup_toList (M \ L); simpa using this
      rcases mem_insert.1 hp with rfl | hp
      · rcases mem_insert.1 hq with h | h
        · exact absurd h.symm hpq
        · rw [mem_singleton.1 h]; simp [hux, hvx]
      · rw [mem_singleton.1 hp] at hpq ⊢
        rcases mem_insert.1 hq with rfl | h
        · simp [hux, hvx]; exact k6OneFactCol_symm _ _
        · exact absurd (mem_singleton.1 h).symm hpq
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | _ :: _ :: _ :: _ => simp [hl] at hlen
  have hc0_pair_x0 : ∀ y ∈ Y, c0 {x0, y} = ⟨(idx y).val, by omega⟩ := by
    intro y hy
    have hyx : y ≠ x0 := ne_of_mem_erase hy
    have hneL : ({x0, y} : Line) ≠ L := fun h => (mem_s6.1 hx0S).1 (h ▸ mem_insert_self _ _)
    have hsub : ({x0, y} : Line) \ L = {x0, y} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl); exact (mem_s6.1 hx0S).1; exact (mem_sdiff.1 (mem_of_mem_erase hy)).2
    have hc2 : (({x0, y} : Line) \ L).card = 2 := by rw [hsub, card_pair hyx.symm]
    simp only [c0, ite_eq_right hneL, dite_eq_left hc2]
    have hlen : (({x0, y} : Line) \ L).toList.length = 2 := by rw [length_toList, hc2]
    match hl : (({x0, y} : Line) \ L).toList with
    | [p, q] =>
      have hp : p ∈ ({x0, y} : Finset P) := hsub ▸ mem_toList.1 (by rw [hl]; simp)
      have hq : q ∈ ({x0, y} : Finset P) := hsub ▸ mem_toList.1 (by rw [hl]; simp)
      have hpq : p ≠ q := by have := hl ▸ nodup_toList (({x0, y} : Line) \ L); simpa using this
      rcases mem_insert.1 hp with rfl | hp
      · rcases mem_insert.1 hq with h | h
        · exact absurd h.symm hpq
        · rw [mem_singleton.1 h]; simp
      · rw [mem_singleton.1 hp] at hpq ⊢
        rcases mem_insert.1 hq with rfl | h
        · simp [hyx]
        · exact absurd (mem_singleton.1 h).symm hpq
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | _ :: _ :: _ :: _ => simp [hl] at hlen
  have hHp_cases : ∀ M ∈ Hp F L, M = L ∨ M ∈ HY ∨ ∃ y ∈ Y, M = {x0, y} := fun M hM => by
    by_cases hML : M = L; · exact Or.inl hML
    by_cases hx0M : x0 ∈ M
    · obtain ⟨y, hy, rfl⟩ := s6_line_eq_pair g hL h6 hx0S hM hx0M; exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨hM, hML, fun z hz => mem_erase.2 ⟨fun h => hx0M (h ▸ (mem_sdiff.1 hz).1),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩))
  have hproper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N := by
    intro M hM N hN hne hnd hEq
    have hcL : c0 L = 0 := by simp [c0]
    rcases hHp_cases M hM with rfl | hMHY | ⟨ym, hym, rfl⟩ <;> rcases hHp_cases N hN with rfl | hNHY | ⟨yn, hyn, rfl⟩
    · exact hne rfl
    · obtain ⟨u, v, huv, hNeq⟩ := card_eq_two.1 (hHY_two N hNHY)
      have hu := (mem_filter.1 hNHY).2.2 (hNeq.symm ▸ mem_insert_self _ _)
      have hv := (mem_filter.1 hNHY).2.2 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [hcL, hc0_pair_Y N (mem_filter.1 hNHY).2.1 u v hu hv huv hNeq] at hEq
      exact k6OneFactCol_ne_zero (idx u) (idx v) (fun h => huv (hidx_inj u hu v hv h)) hEq.symm
    · obtain ⟨p, hpL, hpN⟩ := not_disjoint_iff.1 hnd
      rcases mem_insert.1 hpN with rfl | h; exact (mem_s6.1 hx0S).1 hpL; exact (mem_sdiff.1 (mem_of_mem_erase hyn)).2 ((mem_singleton.1 h) ▸ hpL)
    · obtain ⟨u, v, huv, hMeq⟩ := card_eq_two.1 (hHY_two M hMHY)
      have hu := (mem_filter.1 hMHY).2.2 (hMeq.symm ▸ mem_insert_self _ _)
      have hv := (mem_filter.1 hMHY).2.2 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [hcL, hc0_pair_Y M (mem_filter.1 hMHY).2.1 u v hu hv huv hMeq] at hEq
      exact k6OneFactCol_ne_zero (idx u) (idx v) (fun h => huv (hidx_inj u hu v hv h)) hEq
    · obtain ⟨u1, v1, huv1, hMeq⟩ := card_eq_two.1 (hHY_two M hMHY)
      obtain ⟨u2, v2, huv2, hNeq⟩ := card_eq_two.1 (hHY_two N hNHY)
      have hu1 := (mem_filter.1 hMHY).2.2 (hMeq.symm ▸ mem_insert_self _ _)
      have hv1 := (mem_filter.1 hMHY).2.2 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hu2 := (mem_filter.1 hNHY).2.2 (hNeq.symm ▸ mem_insert_self _ _)
      have hv2 := (mem_filter.1 hNHY).2.2 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [hc0_pair_Y M (mem_filter.1 hMHY).2.1 u1 v1 hu1 hv1 huv1 hMeq,
          hc0_pair_Y N (mem_filter.1 hNHY).2.1 u2 v2 hu2 hv2 huv2 hNeq] at hEq
      obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
      by_cases hpL : p ∈ L
      · have hMA : M ∈ Anc F L := by
          rcases hp_cases (mem_filter.1 hMHY).1 with h | hA | hO
          · exact absurd h (mem_filter.1 hMHY).2.1
          · exact hA
          · exact absurd hpL (disjoint_left.1 (mem_filter.1 hO).2 hpM)
        have hNA : N ∈ Anc F L := by
          rcases hp_cases (mem_filter.1 hNHY).1 with h | hA | hO
          · exact absurd h (mem_filter.1 hNHY).2.1
          · exact hA
          · exact absurd hpL (disjoint_left.1 (mem_filter.1 hO).2 hpN)
        have hfactEq := hidx_fact u1 hu1 v1 hv1 u2 hu2 v2 hv2 huv1 huv2
          (hfid_anc p hpL M (mem_thru.2 ⟨hMA, hpM⟩) N (mem_thru.2 ⟨hNA, hpN⟩) u1 hu1 v1 hv1 huv1 hMeq u2 hu2 v2 hv2 huv2 hNeq)
        have hpairNe : ({idx u1, idx v1} : Finset (Fin 6)) ≠ {idx u2, idx v2} := fun h => by
          have hsub : ∀ z ∈ ({u1, v1} : Finset P), z ∈ ({u2, v2} : Finset P) := fun z hz => by
            rcases mem_insert.1 hz with hz1 | hz
            · rw [hz1]
              have : idx u1 ∈ ({idx u2, idx v2} : Finset (Fin 6)) := h ▸ mem_insert_self _ _
              rcases mem_insert.1 this with h1 | h1
              · exact hidx_inj u1 hu1 u2 hu2 h1 ▸ mem_insert_self _ _
              · exact hidx_inj u1 hu1 v2 hv2 (mem_singleton.1 h1) ▸ mem_insert_of_mem (mem_singleton_self _)
            · rw [mem_singleton.1 hz]
              have : idx v1 ∈ ({idx u2, idx v2} : Finset (Fin 6)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.1 this with h1 | h1
              · exact hidx_inj v1 hv1 u2 hu2 h1 ▸ mem_insert_self _ _
              · exact hidx_inj v1 hv1 v2 hv2 (mem_singleton.1 h1) ▸ mem_insert_of_mem (mem_singleton_self _)
          have hEqP : ({u1, v1} : Finset P) = {u2, v2} := eq_of_subset_of_card_le hsub (by rw [card_pair huv1, card_pair huv2])
          exact hne ((hlineOf_eq M hMHY u1 hu1 v1 hv1 huv1 hMeq).trans (hlineOf_eq N hNHY u1 hu1 v1 hv1 huv1 (hNeq.trans hEqP.symm)).symm)
        exact k6OneFactCol_proper_fact (idx u1) (idx v1) (idx u2) (idx v2)
          (fun h => huv1 (hidx_inj u1 hu1 v1 hv1 h)) (fun h => huv2 (hidx_inj u2 hu2 v2 hv2 h)) hpairNe hfactEq hEq
      · have hpY : p ∈ Y := (mem_filter.1 hMHY).2.2 (mem_sdiff.2 ⟨hpM, hpL⟩)
        have hpM' : p ∈ ({u1, v1} : Finset P) := hMeq ▸ mem_sdiff.2 ⟨hpM, hpL⟩
        have hpN' : p ∈ ({u2, v2} : Finset P) := hNeq ▸ mem_sdiff.2 ⟨hpN, hpL⟩
        have hpairNe : ({u1, v1} : Finset P) ≠ {u2, v2} := fun h => hne ((hlineOf_eq M hMHY u1 hu1 v1 hv1 huv1 hMeq).trans
          (hlineOf_eq N hNHY u1 hu1 v1 hv1 huv1 (hNeq.trans h.symm)).symm)
        rcases mem_insert.1 hpM' with h1 | h1 <;> rcases mem_insert.1 hpN' with h2 | h2
        · rw [← h1] at hEq hpairNe huv1; rw [← h2] at hEq hpairNe huv2
          have hv12 : v1 ≠ v2 := fun h => hpairNe (by rw [h])
          exact k6OneFactCol_proper_vert (idx p) (idx v1) (idx v2)
            (fun h => huv1 (hidx_inj p hpY v1 hv1 h)) (fun h => huv2 (hidx_inj p hpY v2 hv2 h))
            (fun h => hv12 (hidx_inj v1 hv1 v2 hv2 h)) hEq
        · have h2' := mem_singleton.1 h2
          rw [← h1] at hEq hpairNe huv1; rw [← h2'] at hEq hpairNe huv2
          have hv1u2 : v1 ≠ u2 := fun h => hpairNe (by rw [h, pair_comm])
          rw [k6OneFactCol_symm (idx u2) (idx p)] at hEq
          exact k6OneFactCol_proper_vert (idx p) (idx v1) (idx u2)
            (fun h => huv1 (hidx_inj p hpY v1 hv1 h)) (fun h => huv2.symm (hidx_inj p hpY u2 hu2 h))
            (fun h => hv1u2 (hidx_inj v1 hv1 u2 hu2 h)) hEq
        · have h1' := mem_singleton.1 h1
          rw [← h1'] at hEq hpairNe huv1; rw [← h2] at hEq hpairNe huv2
          have hu1v2 : u1 ≠ v2 := fun h => hpairNe (by rw [h, pair_comm])
          rw [k6OneFactCol_symm (idx u1) (idx p)] at hEq
          exact k6OneFactCol_proper_vert (idx p) (idx u1) (idx v2)
            (fun h => huv1.symm (hidx_inj p hpY u1 hu1 h)) (fun h => huv2 (hidx_inj p hpY v2 hv2 h))
            (fun h => hu1v2 (hidx_inj u1 hu1 v2 hv2 h)) hEq
        · have h1' := mem_singleton.1 h1; have h2' := mem_singleton.1 h2
          rw [← h1'] at hEq hpairNe huv1; rw [← h2'] at hEq hpairNe huv2
          have hu12 : u1 ≠ u2 := fun h => hpairNe (by rw [h])
          rw [k6OneFactCol_symm (idx u1) (idx p), k6OneFactCol_symm (idx u2) (idx p)] at hEq
          exact k6OneFactCol_proper_vert (idx p) (idx u1) (idx u2)
            (fun h => huv1.symm (hidx_inj p hpY u1 hu1 h)) (fun h => huv2.symm (hidx_inj p hpY u2 hu2 h))
            (fun h => hu12 (hidx_inj u1 hu1 u2 hu2 h)) hEq
    · obtain ⟨u, v, huv, hMeq⟩ := card_eq_two.1 (hHY_two M hMHY)
      have hu := (mem_filter.1 hMHY).2.2 (hMeq.symm ▸ mem_insert_self _ _)
      have hv := (mem_filter.1 hMHY).2.2 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [hc0_pair_Y M (mem_filter.1 hMHY).2.1 u v hu hv huv hMeq, hc0_pair_x0 yn hyn] at hEq
      have hiuv : idx u ≠ idx v := fun h => huv (hidx_inj u hu v hv h)
      have hge1 : 1 ≤ (k6OneFactCol (idx u) (idx v)).val := by
        have hne0 := k6OneFactCol_ne_zero (idx u) (idx v) hiuv
        have := Fin.ext_iff.1 hEq; omega
      have hle5 : (k6OneFactCol (idx u) (idx v)).val ≤ 5 := by have := congrArg Fin.val hEq; dsimp at this; omega
      have hav := k6OneFactCol_copy_avoid (idx u) (idx v) hiuv hge1 hle5
      obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
      have hpyn : p = yn := by
        rcases mem_insert.1 hpN with rfl | h
        · exfalso; exact ne_of_mem_erase ((mem_filter.1 hMHY).2.2 (mem_sdiff.2 ⟨hpM, (mem_s6.1 hx0S).1⟩)) rfl
        · exact mem_singleton.1 h
      have hynM : yn ∈ ({u, v} : Finset P) := hMeq ▸ mem_sdiff.2 ⟨hpyn ▸ hpM, (mem_sdiff.1 (mem_of_mem_erase hyn)).2⟩
      have hval := congrArg Fin.val hEq; dsimp at hval
      rcases mem_insert.1 hynM with h | h
      · exact hav.1 (hval.trans (congrArg (fun z => (idx z).val) h))
      · exact hav.2 (hval.trans (congrArg (fun z => (idx z).val) (mem_singleton.1 h)))
    · obtain ⟨p, hpM, hpL⟩ := not_disjoint_iff.1 hnd
      rcases mem_insert.1 hpM with rfl | h; exact (mem_s6.1 hx0S).1 hpL; exact (mem_sdiff.1 (mem_of_mem_erase hym)).2 ((mem_singleton.1 h) ▸ hpL)
    · obtain ⟨u, v, huv, hNeq⟩ := card_eq_two.1 (hHY_two N hNHY)
      have hu := (mem_filter.1 hNHY).2.2 (hNeq.symm ▸ mem_insert_self _ _)
      have hv := (mem_filter.1 hNHY).2.2 (hNeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [hc0_pair_x0 ym hym, hc0_pair_Y N (mem_filter.1 hNHY).2.1 u v hu hv huv hNeq] at hEq
      have hiuv : idx u ≠ idx v := fun h => huv (hidx_inj u hu v hv h)
      have hge1 : 1 ≤ (k6OneFactCol (idx u) (idx v)).val := by
        have hne0 := k6OneFactCol_ne_zero (idx u) (idx v) hiuv
        have := Fin.ext_iff.1 hEq.symm; omega
      have hle5 : (k6OneFactCol (idx u) (idx v)).val ≤ 5 := by have := congrArg Fin.val hEq.symm; dsimp at this; omega
      have hav := k6OneFactCol_copy_avoid (idx u) (idx v) hiuv hge1 hle5
      obtain ⟨p, hpM, hpN⟩ := not_disjoint_iff.1 hnd
      have hpym : p = ym := by
        rcases mem_insert.1 hpM with rfl | h
        · exfalso; exact ne_of_mem_erase ((mem_filter.1 hNHY).2.2 (mem_sdiff.2 ⟨hpN, (mem_s6.1 hx0S).1⟩)) rfl
        · exact mem_singleton.1 h
      have hymN : ym ∈ ({u, v} : Finset P) := hNeq ▸ mem_sdiff.2 ⟨hpym ▸ hpN, (mem_sdiff.1 (mem_of_mem_erase hym)).2⟩
      have hval := congrArg Fin.val hEq.symm; dsimp at hval
      rcases mem_insert.1 hymN with h | h
      · exact hav.1 (hval.trans (congrArg (fun z => (idx z).val) h))
      · exact hav.2 (hval.trans (congrArg (fun z => (idx z).val) (mem_singleton.1 h)))
    · rw [hc0_pair_x0 ym hym, hc0_pair_x0 yn hyn] at hEq
      have hvalEq : (idx ym).val = (idx yn).val := by have := congrArg Fin.val hEq; dsimp at this; exact this
      exact hne (congrArg (fun z => ({x0, z} : Line)) (hidx_inj ym hym yn hyn (Fin.ext hvalEq)))
  have hx0_col0 : (0 : Fin 13) ∈ cols F L c0 x0 := by
    have hO := s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2 (ne_of_mem_erase hy0Y).symm
    refine mem_image.2 ⟨{x0, y0}, mem_thru.2 ⟨out_subset_hp g hO, mem_insert_self _ _⟩, ?_⟩
    rw [hc0_pair_x0 y0 hy0Y]; exact Fin.ext (by dsimp; rw [hidx0]; rfl)
  have hx0_no12 : (12 : Fin 13) ∉ cols F L c0 x0 := by
    intro h12; obtain ⟨M, hM, hMc⟩ := mem_image.1 h12
    obtain ⟨y, hy, rfl⟩ := s6_line_eq_pair g hL h6 hx0S (mem_thru.1 hM).1 (mem_thru.1 hM).2
    rw [hc0_pair_x0 y hy] at hMc; have := congrArg Fin.val hMc; dsimp at this; omega
  have hUnused1 : (Unused F L).card = 1 := by rw [unused_card_eq_u h6, hu1]
  refine colorable_of_assemble6 g hL h6 c0 (by simp [c0]) hproper 12 (by decide) (fun _ => x0)
    (fun _ _ => (mem_s6.1 hx0S).1)
    (fun a ha b hb _ => card_le_one.1 (by omega) a ha b hb)
    (fun _ _ => hx0_no12) (fun _ _ _ => hx0_col0) ?_ ?_
  · intro _ x hxL _
    by_cases hxx0 : x = x0
    · left; exact hxx0 ▸ hx0_col0
    · right
      have hxY : x ∈ Y := mem_erase.2 ⟨hxx0, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩
      obtain ⟨vk, hvk_ne, hvk12⟩ := k6OneFactCol_gamma_cov (idx x)
      obtain ⟨v, hvY, hvIdx⟩ := hidx_surj vk
      have hxv : x ≠ v := fun h => hvk_ne (hvIdx ▸ congrArg idx h)
      have hL' := hlineOf x hxY v hvY hxv
      refine mem_image.2 ⟨lineOf x v, mem_thru.2 ⟨(mem_filter.1 hL'.1).1,
        (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_self _ _)).1⟩, ?_⟩
      rw [hc0_pair_Y _ (mem_filter.1 hL'.1).2.1 x v hxY hvY hxv hL'.2, hvIdx, hvk12]
  · intro a haL hra1 x hxL haxF
    have h0a : (0 : Fin 13) ∈ cols F L c0 a :=
      mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩, by simp [c0]⟩
    have hra_le3 : r F L a ≤ 3 := by have := r_le_of_s6_card g h6 haL; rw [hS6eq, card_singleton] at this; omega
    by_cases hxx0 : x = x0
    · rw [hxx0]
      have ho6 : o F L x0 = 6 := (mem_s6.1 hx0S).2
      have h0in : (0 : Fin 13) ∈ cols F L c0 a ∩ cols F L c0 x0 := mem_inter.2 ⟨h0a, hx0_col0⟩
      have hcopy_in_x0 : ∀ c : Fin 13, 1 ≤ c.val → c.val ≤ 5 → c ∈ cols F L c0 x0 := fun c h1 h5 => by
        obtain ⟨y, hyY, hyIdx⟩ := hidx_surj ⟨c.val, by omega⟩
        have hO := s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hyY)).2 (ne_of_mem_erase hyY).symm
        refine mem_image.2 ⟨{x0, y}, mem_thru.2 ⟨out_subset_hp g hO, mem_insert_self _ _⟩, ?_⟩
        rw [hc0_pair_x0 y hyY]; exact Fin.ext (by dsimp; rw [hyIdx])
      by_cases hra1' : r F L a = 1
      · have : 1 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := card_pos.2 ⟨0, h0in⟩; omega
      · obtain ⟨M0, hM0⟩ := card_pos.1 (by unfold r at hra1; omega : 0 < (thru (Anc F L) a).card)
        have hM0HY := hAnc_HY M0 (mem_thru.1 hM0).1
        obtain ⟨u0, v0, huv0, hM0eq⟩ := card_eq_two.1 (hHY_two M0 hM0HY)
        have hu0 := (mem_filter.1 hM0HY).2.2 (hM0eq.symm ▸ mem_insert_self _ _)
        have hv0 := (mem_filter.1 hM0HY).2.2 (hM0eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        let f_a : Fin 5 := k6OneFactId (idx u0) (idx v0)
        have hf_a_eq : ∀ M ∈ thru (Anc F L) a, ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → M \ L = {u, v} →
            k6OneFactId (idx u) (idx v) = f_a := fun M hMa u hu v hv huv hMeq =>
          hidx_fact u hu v hv u0 hu0 v0 hv0 huv huv0 (hfid_anc a haL M hMa M0 hM0 u hu v hv huv hMeq u0 hu0 v0 hv0 huv0 hM0eq)
        obtain ⟨i1, j1, i2, j2, hij1, hij2, hpne, hf1, hf2, h1ge, h1le, h2ge, h2le, hcne⟩ :=
          k6OneFactCol_fact_two_copies f_a
        obtain ⟨p1, hp1Y, hp1i⟩ := hidx_surj i1; obtain ⟨q1, hq1Y, hq1i⟩ := hidx_surj j1
        obtain ⟨p2, hp2Y, hp2i⟩ := hidx_surj i2; obtain ⟨q2, hq2Y, hq2i⟩ := hidx_surj j2
        have hpq1 : p1 ≠ q1 := fun h => hij1 (hp1i ▸ hq1i ▸ congrArg idx h)
        have hpq2 : p2 ≠ q2 := fun h => hij2 (hp2i ▸ hq2i ▸ congrArg idx h)
        have hL1 := hlineOf p1 hp1Y q1 hq1Y hpq1
        have hL2 := hlineOf p2 hp2Y q2 hq2Y hpq2
        have hL12_ne : lineOf p1 q1 ≠ lineOf p2 q2 := fun h => hpne (by
          have hEqP : ({p1, q1} : Finset P) = {p2, q2} := hL1.2.symm.trans ((congrArg (· \ L) h).trans hL2.2)
          rw [← hp1i, ← hq1i, ← hp2i, ← hq2i]
          have : ({p1, q1} : Finset P).image idx = ({p2, q2} : Finset P).image idx := congrArg (Finset.image idx) hEqP
          simpa using this)
        have hthird_le1 : ((thru (Anc F L) a) \ {lineOf p1 q1, lineOf p2 q2}).card ≤ 1 := by
          apply card_le_one.2; intro A hA B hB
          obtain ⟨hAa, hAnot⟩ := mem_sdiff.1 hA; obtain ⟨hBa, hBnot⟩ := mem_sdiff.1 hB
          have hAHY := hAnc_HY A (mem_thru.1 hAa).1; have hBHY := hAnc_HY B (mem_thru.1 hBa).1
          obtain ⟨ua, va, huva, hAeq⟩ := card_eq_two.1 (hHY_two A hAHY)
          obtain ⟨ub, vb, huvb, hBeq⟩ := card_eq_two.1 (hHY_two B hBHY)
          have hua := (mem_filter.1 hAHY).2.2 (hAeq.symm ▸ mem_insert_self _ _)
          have hva := (mem_filter.1 hAHY).2.2 (hAeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
          have hub := (mem_filter.1 hBHY).2.2 (hBeq.symm ▸ mem_insert_self _ _)
          have hvb := (mem_filter.1 hBHY).2.2 (hBeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
          have hfaA := hf_a_eq A hAa ua hua va hva huva hAeq
          have hfaB := hf_a_eq B hBa ub hub vb hvb huvb hBeq
          have hpair_eq_of_idx : ∀ x y : P, x ∈ Y → y ∈ Y → x ≠ y → ∀ x' y' : P, x' ∈ Y → y' ∈ Y → x' ≠ y' →
              ({idx x, idx y} : Finset (Fin 6)) = {idx x', idx y'} → ({x, y} : Finset P) = {x', y'} := by
            intro x y hx hy hxy x' y' hx' hy' hxy' hEq
            refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_pair hxy, card_pair hxy'])
            rcases mem_insert.1 hz with hz1 | hz
            · rw [hz1]
              have : idx x ∈ ({idx x', idx y'} : Finset (Fin 6)) := hEq ▸ mem_insert_self _ _
              rcases mem_insert.1 this with h | h
              · exact hidx_inj x hx x' hx' h ▸ mem_insert_self _ _
              · exact hidx_inj x hx y' hy' (mem_singleton.1 h) ▸ mem_insert_of_mem (mem_singleton_self _)
            · rw [mem_singleton.1 hz]
              have : idx y ∈ ({idx x', idx y'} : Finset (Fin 6)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.1 this with h | h
              · exact hidx_inj y hy x' hx' h ▸ mem_insert_self _ _
              · exact hidx_inj y hy y' hy' (mem_singleton.1 h) ▸ mem_insert_of_mem (mem_singleton_self _)
          have hna1 : ({idx ua, idx va} : Finset (Fin 6)) ≠ {i1, j1} := fun h => hAnot (mem_insert.2 (Or.inl (hlineOf_eq A hAHY p1 hp1Y q1 hq1Y hpq1
            (hAeq.trans (hpair_eq_of_idx ua va hua hva huva p1 q1 hp1Y hq1Y hpq1 (by rw [hp1i, hq1i]; exact h))))))
          have hna2 : ({idx ua, idx va} : Finset (Fin 6)) ≠ {i2, j2} := fun h => hAnot (mem_insert.2 (Or.inr (mem_singleton.2 (hlineOf_eq A hAHY p2 hp2Y q2 hq2Y hpq2
            (hAeq.trans (hpair_eq_of_idx ua va hua hva huva p2 q2 hp2Y hq2Y hpq2 (by rw [hp2i, hq2i]; exact h)))))))
          have hnb1 : ({idx ub, idx vb} : Finset (Fin 6)) ≠ {i1, j1} := fun h => hBnot (mem_insert.2 (Or.inl (hlineOf_eq B hBHY p1 hp1Y q1 hq1Y hpq1
            (hBeq.trans (hpair_eq_of_idx ub vb hub hvb huvb p1 q1 hp1Y hq1Y hpq1 (by rw [hp1i, hq1i]; exact h))))))
          have hnb2 : ({idx ub, idx vb} : Finset (Fin 6)) ≠ {i2, j2} := fun h => hBnot (mem_insert.2 (Or.inr (mem_singleton.2 (hlineOf_eq B hBHY p2 hp2Y q2 hq2Y hpq2
            (hBeq.trans (hpair_eq_of_idx ub vb hub hvb huvb p2 q2 hp2Y hq2Y hpq2 (by rw [hp2i, hq2i]; exact h)))))))
          have hEqIdx : ({idx ua, idx va} : Finset (Fin 6)) = {idx ub, idx vb} := by
            by_contra hneX
            have htot := k6OneFactId_card3 f_a
            have hmem3 : ∀ u v : Fin 6, u ≠ v → k6OneFactId u v = f_a →
                ({u, v} : Finset (Fin 6)) ∈ univ.filter (fun e : Finset (Fin 6) => e.card = 2 ∧ ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ k6OneFactId x y = f_a) :=
              fun u v huv hf' => mem_filter.2 ⟨mem_univ _, card_pair huv, u, mem_insert_self _ _, v, mem_insert_of_mem (mem_singleton_self _), huv, hf'⟩
            have h4sub : ({({i1, j1} : Finset (Fin 6)), {i2, j2}, {idx ua, idx va}, {idx ub, idx vb}} : Finset (Finset (Fin 6))) ⊆
                univ.filter (fun e : Finset (Fin 6) => e.card = 2 ∧ ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ k6OneFactId x y = f_a) := by
              intro e he
              rcases mem_insert.1 he with rfl | he; · exact hmem3 i1 j1 hij1 hf1
              rcases mem_insert.1 he with rfl | he; · exact hmem3 i2 j2 hij2 hf2
              rcases mem_insert.1 he with rfl | he; · exact hmem3 _ _ (fun h => huva (hidx_inj ua hua va hva h)) hfaA
              · rw [mem_singleton.1 he]; exact hmem3 _ _ (fun h => huvb (hidx_inj ub hub vb hvb h)) hfaB
            have hc4 : ({({i1, j1} : Finset (Fin 6)), {i2, j2}, {idx ua, idx va}, {idx ub, idx vb}} : Finset (Finset (Fin 6))).card = 4 := by
              rw [card_insert_of_notMem (by simp [hpne, hna1.symm, hnb1.symm]),
                  card_insert_of_notMem (by simp [hna2.symm, hnb2.symm]), card_pair hneX]
            have := hc4 ▸ card_le_card h4sub; omega
          have hEqP := hpair_eq_of_idx ua va hua hva huva ub vb hub hvb huvb hEqIdx
          exact (hlineOf_eq A hAHY ua hua va hva huva hAeq).trans (hlineOf_eq B hBHY ua hua va hva huva (hBeq.trans hEqP.symm)).symm
        have hcolL1 : c0 (lineOf p1 q1) = k6OneFactCol i1 j1 := by
          rw [hc0_pair_Y _ (mem_filter.1 hL1.1).2.1 p1 q1 hp1Y hq1Y hpq1 hL1.2, hp1i, hq1i]
        have hcolL2 : c0 (lineOf p2 q2) = k6OneFactCol i2 j2 := by
          rw [hc0_pair_Y _ (mem_filter.1 hL2.1).2.1 p2 q2 hp2Y hq2Y hpq2 hL2.2, hp2i, hq2i]
        have hsplit := card_sdiff_add_card_inter (thru (Anc F L) a) ({lineOf p1 q1, lineOf p2 q2} : Finset Line)
        by_cases hra2 : r F L a = 2
        · have hinter_pos : 1 ≤ ((thru (Anc F L) a) ∩ {lineOf p1 q1, lineOf p2 q2}).card := by unfold r at hra2; omega
          obtain ⟨M, hM⟩ := card_pos.1 hinter_pos
          obtain ⟨hMa, hM12⟩ := mem_inter.1 hM
          rcases mem_insert.1 hM12 with hM1 | hM2
          · rw [hM1] at hMa
            have hca : k6OneFactCol i1 j1 ∈ cols F L c0 a := mem_image.2 ⟨lineOf p1 q1, mem_thru.2 ⟨(mem_filter.1 hL1.1).1, (mem_thru.1 hMa).2⟩, hcolL1⟩
            have hcx : k6OneFactCol i1 j1 ∈ cols F L c0 x0 := hcopy_in_x0 _ h1ge h1le
            have h2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := by
              rw [← card_pair (k6OneFactCol_ne_zero i1 j1 hij1).symm]; apply card_le_card; intro z hz
              rcases mem_insert.1 hz with rfl | hz
              · exact h0in
              · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
            omega
          · rw [mem_singleton.1 hM2] at hMa
            have hca : k6OneFactCol i2 j2 ∈ cols F L c0 a := mem_image.2 ⟨lineOf p2 q2, mem_thru.2 ⟨(mem_filter.1 hL2.1).1, (mem_thru.1 hMa).2⟩, hcolL2⟩
            have hcx : k6OneFactCol i2 j2 ∈ cols F L c0 x0 := hcopy_in_x0 _ h2ge h2le
            have h2 : 2 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := by
              rw [← card_pair (k6OneFactCol_ne_zero i2 j2 hij2).symm]; apply card_le_card; intro z hz
              rcases mem_insert.1 hz with rfl | hz
              · exact h0in
              · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca, hcx⟩
            omega
        · have hra3 : r F L a = 3 := by omega
          have hinter2 : ((thru (Anc F L) a) ∩ {lineOf p1 q1, lineOf p2 q2}).card = 2 := by
            have hle2 : ((thru (Anc F L) a) ∩ {lineOf p1 q1, lineOf p2 q2}).card ≤ 2 :=
              (card_le_card inter_subset_right).trans (by rw [card_pair hL12_ne])
            unfold r at hra3; omega
          have hEq2 : (thru (Anc F L) a) ∩ {lineOf p1 q1, lineOf p2 q2} = {lineOf p1 q1, lineOf p2 q2} :=
            eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hL12_ne, hinter2])
          have hM1a : lineOf p1 q1 ∈ thru (Anc F L) a := (mem_inter.1 (hEq2.symm ▸ mem_insert_self _ _)).1
          have hM2a : lineOf p2 q2 ∈ thru (Anc F L) a := (mem_inter.1 (hEq2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          have hca1 : k6OneFactCol i1 j1 ∈ cols F L c0 a := mem_image.2 ⟨lineOf p1 q1, mem_thru.2 ⟨(mem_filter.1 hL1.1).1, (mem_thru.1 hM1a).2⟩, hcolL1⟩
          have hca2 : k6OneFactCol i2 j2 ∈ cols F L c0 a := mem_image.2 ⟨lineOf p2 q2, mem_thru.2 ⟨(mem_filter.1 hL2.1).1, (mem_thru.1 hM2a).2⟩, hcolL2⟩
          have hcx1 : k6OneFactCol i1 j1 ∈ cols F L c0 x0 := hcopy_in_x0 _ h1ge h1le
          have hcx2 : k6OneFactCol i2 j2 ∈ cols F L c0 x0 := hcopy_in_x0 _ h2ge h2le
          have h3 : 3 ≤ (cols F L c0 a ∩ cols F L c0 x0).card := by
            have hc3 : ({(0 : Fin 13), k6OneFactCol i1 j1, k6OneFactCol i2 j2} : Finset (Fin 13)).card = 3 := by
              rw [card_insert_of_notMem (by simp [(k6OneFactCol_ne_zero i1 j1 hij1).symm, (k6OneFactCol_ne_zero i2 j2 hij2).symm]), card_pair hcne]
            rw [← hc3]; apply card_le_card; intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact h0in
            rcases mem_insert.1 hz with rfl | hz
            · exact mem_inter.2 ⟨hca1, hcx1⟩
            · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hca2, hcx2⟩
          omega
    · have hxY : x ∈ Y := mem_erase.2 ⟨hxx0, mem_sdiff.2 ⟨mem_univ _, hxL⟩⟩
      have ho_le5 : o F L x ≤ 5 := by
        have hb := outside_budget g hxL; rw [card_outside_seven h6] at hb
        have hne6 : o F L x ≠ 6 := fun h => hxx0 (mem_singleton.1 (hS6eq ▸ mem_s6.2 ⟨hxL, h⟩))
        omega
      have hra_le2 : r F L a ≤ 2 := by
        by_contra hgt; have hra3 : r F L a = 3 := by omega
        have hpd : (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := by
          intro M hM N hN hne; rw [Function.onFun, disjoint_left]; intro z hzM hzN
          have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ haL)
          exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hza
            (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
        have hsubY : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
          obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 (hAnc_HY M (mem_thru.1 hMa).1)).2.2 hzM
        have h6c : ((thru (Anc F L) a).biUnion (fun M => M \ L)).card = 6 := by
          rw [card_biUnion hpd]
          have hcongr : ∑ M ∈ thru (Anc F L) a, (M \ L).card = ∑ _M ∈ thru (Anc F L) a, 2 :=
            sum_congr rfl fun M hM => hHY_two M (hAnc_HY M (mem_thru.1 hM).1)
          rw [hcongr, sum_const]; unfold r at hra3; rw [hra3]; rfl
        have hEqY : (thru (Anc F L) a).biUnion (fun M => M \ L) = Y := eq_of_subset_of_card_le hsubY (by omega)
        obtain ⟨M, hMa, hxM⟩ := mem_biUnion.1 (hEqY.symm ▸ hxY)
        exact not_pair g (mem_thru.1 hMa).1 haL hxL (mem_thru.1 hMa).2 (mem_sdiff.1 hxM).1 haxF
      by_cases hsum6 : r F L a + o F L x ≤ 6
      · omega
      · have ho5 : o F L x = 5 := by omega
        have hxy0 : x = y0 := ho5_only_y0 x hxY ho5
        rw [hxy0] at hxL hxY ⊢
        have hO := s6_pair_out g hL h6 hx0S hxL (ne_of_mem_erase hxY).symm
        have h0x : (0 : Fin 13) ∈ cols F L c0 y0 := by
          refine mem_image.2 ⟨{x0, y0}, mem_thru.2 ⟨out_subset_hp g hO, mem_insert_of_mem (mem_singleton_self _)⟩, ?_⟩
          rw [hc0_pair_x0 y0 hy0Y]; exact Fin.ext (by dsimp; rw [hidx0]; rfl)
        have h1 : 1 ≤ (cols F L c0 a ∩ cols F L c0 y0).card := card_pos.2 ⟨0, mem_inter.2 ⟨h0a, h0x⟩⟩
        rw [hxy0] at ho5; omega

/-- Stergeval (`∀ M ∈ OutY, y0 ∈ M`) levert een 1-factorisatie `fid` met wortel `y0`. -/
private theorem k6_onefact_star_fid {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0}) (hu1 : u F L = 1) (hD6all : D6 F L = univ \ L)
    (y0 : P) (hy0Y : y0 ∈ (univ \ L).erase x0)
    (hstar : ∀ M ∈ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase x0), y0 ∈ M) :
    ∃ fid : P → P → Fin 5,
      (∀ y ∈ (univ \ L).erase x0, o F L y = 5 → y = y0) ∧
      (∀ u ∈ (univ \ L).erase x0, ∀ v ∈ (univ \ L).erase x0, fid u v = fid v u) ∧
      (∀ p ∈ (univ \ L).erase x0, ∀ u ∈ (univ \ L).erase x0, ∀ v ∈ (univ \ L).erase x0,
        p ≠ u → p ≠ v → u ≠ v → fid p u ≠ fid p v) ∧
      (∀ a ∈ L, ∀ M ∈ thru (Anc F L) a, ∀ N ∈ thru (Anc F L) a,
        ∀ u1 ∈ (univ \ L).erase x0, ∀ v1 ∈ (univ \ L).erase x0, u1 ≠ v1 → M \ L = {u1, v1} →
        ∀ u2 ∈ (univ \ L).erase x0, ∀ v2 ∈ (univ \ L).erase x0, u2 ≠ v2 → N \ L = {u2, v2} →
        fid u1 v1 = fid u2 v2) := by
  classical
  have hx0S : x0 ∈ S6 F L := hS6eq ▸ mem_singleton_self x0
  let Y : Finset P := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let HY : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  let OutY : Finset Line := (Out F L).filter (fun M => M \ L ⊆ Y)
  let Used : Finset P := L.filter (fun a => 0 < r F L a)
  have hUsed5 : Used.card = 5 := by
    dsimp only [Used]; unfold u at hu1
    have := card_le_card (show L.filter (fun a => 0 < r F L a) ⊆ L from filter_subset _ _); omega
  let eU : Used ≃ Fin 5 := Used.equivFin.trans (finCongr hUsed5)
  have hAnc_HY : ∀ M ∈ Anc F L, M ∈ HY := fun M hMA => by
    have h2 := two_sdiff g (mem_union_left _ hMA)
    exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩,
      fun h => by rw [h, sdiff_self] at h2; simp at h2,
      fun z hz => mem_erase.2 ⟨fun h => s6_not_mem_anc g h6 hx0S hMA (h ▸ (mem_sdiff.1 hz).1),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
  have hHY_two : ∀ M ∈ HY, (M \ L).card = 2 := fun M hM => by
    obtain ⟨hMHp, hMne, hsub⟩ := mem_filter.1 hM
    have hge2 : 2 ≤ (M \ L).card := by
      rcases hp_cases hMHp with rfl | hA | hO; exact absurd rfl hMne
      exact two_sdiff g (mem_union_left _ hA); exact two_sdiff g (mem_union_right _ hO)
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
    exact d6_all_pairs g h6 (hD6all.symm ▸ mem_of_mem_erase (hsub hu)) hMHp hMne (mem_sdiff.1 hu).1
  have hpair_HY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ M ∈ HY, M \ L = {u, v} := fun u hu v hv huv => by
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (hD6all.symm ▸ mem_of_mem_erase hu) (mem_sdiff.1 (mem_of_mem_erase hv)).2 huv
    refine ⟨N, mem_filter.2 ⟨hNH, hNL, by rw [hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hu; rw [mem_singleton.1 hz]; exact hv⟩, hNeq⟩
  let lineOf (u v : P) : Line :=
    if h : u ∈ Y ∧ v ∈ Y ∧ u ≠ v then Classical.choose (hpair_HY u h.1 v h.2.1 h.2.2) else ∅
  have hlineOf : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → lineOf u v ∈ HY ∧ lineOf u v \ L = {u, v} := fun u hu v hv huv => by
    simp only [lineOf, dite_eq_left (And.intro hu (And.intro hv huv))]; exact Classical.choose_spec (hpair_HY u hu v hv huv)
  have hlineOf_eq : ∀ M ∈ HY, ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → M \ L = {u, v} → M = lineOf u v := fun M hM u hu v hv huv hEq => by
    have hL' := hlineOf u hu v hv huv
    exact g.eq (mem_filter.1 (mem_filter.1 hM).1).1 (mem_filter.1 (mem_filter.1 hL'.1).1).1 huv
      (mem_sdiff.1 (hEq.symm ▸ mem_insert_self _ _)).1
      (mem_sdiff.1 (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_self _ _)).1
      (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hlineOf_symm : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → lineOf u v = lineOf v u := fun u hu v hv huv =>
    hlineOf_eq _ (hlineOf u hu v hv huv).1 v hv u hu huv.symm (by rw [(hlineOf u hu v hv huv).2, pair_comm])
  have hAnc_anc : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
    obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
    exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  let K5 := Y.erase y0
  have hK5_5 : K5.card = 5 := by rw [card_erase_of_mem hy0Y, hY6]
  have hK5_anc : ∀ u ∈ K5, ∀ v ∈ K5, u ≠ v → lineOf u v ∈ Anc F L := fun u hu v hv huv => by
    have hL' := hlineOf u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) huv
    rcases hp_cases (mem_filter.1 hL'.1).1 with h | hA | hO
    · exact absurd h (mem_filter.1 hL'.1).2.1
    · exact hA
    · exfalso
      have hy0in : y0 ∈ lineOf u v \ L := mem_sdiff.2 ⟨hstar _ (mem_filter.2 ⟨hO, (mem_filter.1 hL'.1).2.2⟩), (mem_sdiff.1 (mem_of_mem_erase hy0Y)).2⟩
      rw [hL'.2] at hy0in; rcases mem_insert.1 hy0in with h | h
      · exact ne_of_mem_erase hu h.symm
      · exact ne_of_mem_erase hv (mem_singleton.1 h).symm
  let AncK5 (a : P) : Finset Line := (thru (Anc F L) a).filter (fun M => M \ L ⊆ K5)
  have hAncK5_pd : ∀ a ∈ Used, (AncK5 a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun a ha M hM N hN hne => by
    rw [Function.onFun, disjoint_left]; intro z hzM hzN
    have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ (mem_filter.1 ha).1)
    exact hne (g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hM).1).1).1 (mem_filter.1 (mem_thru.1 (mem_filter.1 hN).1).1).1 hza
      (mem_sdiff.1 hzM).1 (mem_thru.1 (mem_filter.1 hM).1).2 (mem_sdiff.1 hzN).1 (mem_thru.1 (mem_filter.1 hN).1).2)
  have hAncK5_le2 : ∀ a ∈ Used, (AncK5 a).card ≤ 2 := fun a ha => by
    have hsub : (AncK5 a).biUnion (fun M => M \ L) ⊆ K5 := fun z hz => by
      obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 hM).2 hzM
    have h2 : 2 * (AncK5 a).card ≤ ((AncK5 a).biUnion (fun M => M \ L)).card := by
      rw [card_biUnion (hAncK5_pd a ha)]
      have hsum := card_nsmul_le_sum (AncK5 a) (fun M => (M \ L).card) 2 (fun M hM =>
        two_sdiff g (mem_union_left _ (mem_thru.1 (mem_filter.1 hM).1).1))
      change (AncK5 a).card * 2 ≤ _ at hsum; omega
    have := h2.trans (card_le_card hsub); omega
  have hK5_total : ∑ a ∈ Used, (AncK5 a).card = 10 := by
    have hdisj : (Used : Set P).PairwiseDisjoint AncK5 := fun a ha b hb hab => by
      rw [Function.onFun, disjoint_left]; intro M hMa hMb
      exact hab (hAnc_uniq M (mem_thru.1 (mem_filter.1 hMa).1).1 a b (mem_filter.1 ha).1 (mem_filter.1 hb).1
        (mem_thru.1 (mem_filter.1 hMa).1).2 (mem_thru.1 (mem_filter.1 hMb).1).2)
    rw [← card_biUnion hdisj]
    have hEq10 : (Used.biUnion AncK5).card = (K5.powersetCard 2).card := by
      refine card_bij (fun M _ => M \ L) (fun M hM => ?_) (fun M1 hM1 M2 hM2 hEq => ?_) (fun e he => ?_)
      · obtain ⟨a, _, hMa⟩ := mem_biUnion.1 hM
        exact mem_powersetCard.2 ⟨(mem_filter.1 hMa).2, hHY_two M (hAnc_HY M (mem_thru.1 (mem_filter.1 hMa).1).1)⟩
      · obtain ⟨a1, _, hM1a⟩ := mem_biUnion.1 hM1; obtain ⟨a2, _, hM2a⟩ := mem_biUnion.1 hM2
        have hM1HY := hAnc_HY M1 (mem_thru.1 (mem_filter.1 hM1a).1).1
        have hM2HY := hAnc_HY M2 (mem_thru.1 (mem_filter.1 hM2a).1).1
        obtain ⟨u, v, huv, h1⟩ := card_eq_two.1 (hHY_two M1 hM1HY)
        have hu := (mem_filter.1 hM1HY).2.2 (h1.symm ▸ mem_insert_self _ _)
        have hv := (mem_filter.1 hM1HY).2.2 (h1.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        exact (hlineOf_eq M1 hM1HY u hu v hv huv h1).trans (hlineOf_eq M2 hM2HY u hu v hv huv (hEq.symm.trans h1)).symm
      · obtain ⟨hsub, hc2⟩ := mem_powersetCard.1 he; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc2
        have huK : u ∈ K5 := hsub (mem_insert_self _ _); have hvK : v ∈ K5 := hsub (mem_insert_of_mem (mem_singleton_self _))
        obtain ⟨a, haU, hMa⟩ := hAnc_anc _ (hK5_anc u huK v hvK huv)
        refine ⟨lineOf u v, mem_biUnion.2 ⟨a, haU, mem_filter.2 ⟨hMa, ?_⟩⟩,
          (hlineOf u (mem_of_mem_erase huK) v (mem_of_mem_erase hvK) huv).2⟩
        rw [(hlineOf u (mem_of_mem_erase huK) v (mem_of_mem_erase hvK) huv).2]; exact hsub
    rw [hEq10, card_powersetCard, hK5_5]; decide
  have hAncK5_eq2 : ∀ a ∈ Used, (AncK5 a).card = 2 := fun a ha => by
    by_contra hne
    have hlt : (AncK5 a).card ≤ 1 := by have := hAncK5_le2 a ha; omega
    have hsum : ∑ b ∈ Used, (AncK5 b).card ≤ 9 := by
      rw [← add_sum_erase _ _ ha]
      have hrest : ∑ b ∈ Used.erase a, (AncK5 b).card ≤ ∑ _b ∈ Used.erase a, 2 :=
        sum_le_sum fun b hb => hAncK5_le2 b (mem_of_mem_erase hb)
      rw [sum_const, card_erase_of_mem ha, hUsed5] at hrest; change _ ≤ 4 * 2 at hrest; omega
    omega
  have hmiss_ex : ∀ a ∈ Used, ∃! v ∈ K5, ∀ M ∈ AncK5 a, v ∉ M := fun a ha => by
    have hsub : (AncK5 a).biUnion (fun M => M \ L) ⊆ K5 := fun z hz => by
      obtain ⟨M, hM, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 hM).2 hzM
    have h4 : ((AncK5 a).biUnion (fun M => M \ L)).card = 4 := by
      rw [card_biUnion (hAncK5_pd a ha)]
      have hcongr : ∑ M ∈ AncK5 a, (M \ L).card = ∑ _M ∈ AncK5 a, 2 :=
        sum_congr rfl fun M hM => hHY_two M (hAnc_HY M (mem_thru.1 (mem_filter.1 hM).1).1)
      rw [hcongr, sum_const, hAncK5_eq2 a ha]; rfl
    have h1 : (K5 \ (AncK5 a).biUnion (fun M => M \ L)).card = 1 := by rw [card_sdiff_of_subset hsub, hK5_5, h4]
    obtain ⟨v, hvEq⟩ := card_eq_one.1 h1
    have hvS : v ∈ K5 \ (AncK5 a).biUnion (fun M => M \ L) := hvEq ▸ mem_singleton_self v
    have hvK : v ∈ K5 := (mem_sdiff.1 hvS).1
    have hvNot : v ∉ (AncK5 a).biUnion (fun M => M \ L) := (mem_sdiff.1 hvS).2
    refine ⟨v, ⟨hvK, fun M hM hvM => hvNot
      (mem_biUnion.2 ⟨M, hM, mem_sdiff.2 ⟨hvM, (mem_sdiff.1 (mem_of_mem_erase (mem_of_mem_erase hvK))).2⟩⟩)⟩, ?_⟩
    intro w ⟨hwK, hwNot⟩
    exact mem_singleton.1 (hvEq ▸ mem_sdiff.2 ⟨hwK, fun h => by
      obtain ⟨M, hM, hwM⟩ := mem_biUnion.1 h; exact hwNot M hM (mem_sdiff.1 hwM).1⟩)
  have hmiss_rev : ∀ v ∈ K5, ∃! a ∈ Used, ∀ M ∈ AncK5 a, v ∉ M := fun v hvK => by
    -- Aantal ankers in Used die v dekken in K5 is precies 4 (bijectie met K5.erase v)!
    have hcov4 : (Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M)).card = 4 := by
      have hle1 : ∀ w ∈ K5.erase v, ∃ a ∈ Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M), lineOf v w ∈ AncK5 a := fun w hw => by
        obtain ⟨a, haU, hMa⟩ := hAnc_anc _ (hK5_anc v hvK w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
        have hMin : lineOf v w ∈ AncK5 a := mem_filter.2 ⟨hMa, by
          rw [(hlineOf v (mem_of_mem_erase hvK) w (mem_of_mem_erase (mem_of_mem_erase hw)) (ne_of_mem_erase hw).symm).2]
          intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hvK; rw [mem_singleton.1 hz]; exact mem_of_mem_erase hw⟩
        exact ⟨a, mem_filter.2 ⟨haU, lineOf v w, hMin,
          (mem_sdiff.1 ((hlineOf v (mem_of_mem_erase hvK) w (mem_of_mem_erase (mem_of_mem_erase hw)) (ne_of_mem_erase hw).symm).2.symm ▸ mem_insert_self _ _)).1⟩, hMin⟩
      have hge4 : (K5.erase v).card ≤ (Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M)).card := by
        refine countVia (K5.erase v) (Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M)) (fun w a => lineOf v w ∈ AncK5 a) hle1 ?_
        intro w1 hw1 w2 hw2 a ha h1 h2
        have hEqM : lineOf v w1 = lineOf v w2 := by
          by_contra hne
          have hdisj : Disjoint (lineOf v w1 \ L) (lineOf v w2 \ L) := hAncK5_pd a (mem_filter.1 ha).1 h1 h2 hne
          exact disjoint_left.1 hdisj
            ((hlineOf v (mem_of_mem_erase hvK) w1 (mem_of_mem_erase (mem_of_mem_erase hw1)) (ne_of_mem_erase hw1).symm).2.symm ▸ mem_insert_self _ _)
            ((hlineOf v (mem_of_mem_erase hvK) w2 (mem_of_mem_erase (mem_of_mem_erase hw2)) (ne_of_mem_erase hw2).symm).2.symm ▸ mem_insert_self _ _)
        have hw1in : w1 ∈ ({v, w2} : Finset P) :=
          (hlineOf v (mem_of_mem_erase hvK) w2 (mem_of_mem_erase (mem_of_mem_erase hw2)) (ne_of_mem_erase hw2).symm).2 ▸ hEqM ▸
          (hlineOf v (mem_of_mem_erase hvK) w1 (mem_of_mem_erase (mem_of_mem_erase hw1)) (ne_of_mem_erase hw1).symm).2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 hw1in with h | h; exact absurd h (ne_of_mem_erase hw1); exact mem_singleton.1 h
      have hle4 : (Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M)).card ≤ (K5.erase v).card := by
        refine countVia (Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M)) (K5.erase v)
          (fun a w => ∃ M ∈ AncK5 a, v ∈ M ∧ w ∈ M) ?_ ?_
        · intro a ha; obtain ⟨_, M, hM, hvM⟩ := mem_filter.1 ha
          have h2 := hHY_two M (hAnc_HY M (mem_thru.1 (mem_filter.1 hM).1).1)
          obtain ⟨w, hwML, hwv⟩ := exists_mem_ne (s := M \ L) (by omega) v
          exact ⟨w, mem_erase.2 ⟨hwv, (mem_filter.1 hM).2 hwML⟩, M, hM, hvM, (mem_sdiff.1 hwML).1⟩
        · intro a1 ha1 a2 ha2 w hw ⟨M1, hM1, hv1, hw1⟩ ⟨M2, hM2, hv2, hw2⟩
          have hM12 : M1 = M2 := g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hM1).1).1).1
            (mem_filter.1 (mem_thru.1 (mem_filter.1 hM2).1).1).1 (ne_of_mem_erase hw).symm hv1 hw1 hv2 hw2
          exact hAnc_uniq M1 (mem_thru.1 (mem_filter.1 hM1).1).1 a1 a2
            (mem_filter.1 (mem_filter.1 ha1).1).1 (mem_filter.1 (mem_filter.1 ha2).1).1
            (mem_thru.1 (mem_filter.1 hM1).1).2 (hM12 ▸ (mem_thru.1 (mem_filter.1 hM2).1).2)
      rw [card_erase_of_mem hvK, hK5_5] at hge4 hle4; omega
    have h1 : (Used \ Used.filter (fun a => ∃ M ∈ AncK5 a, v ∈ M)).card = 1 := by
      rw [card_sdiff_of_subset (filter_subset _ _), hUsed5, hcov4]
    obtain ⟨a, haEq⟩ := card_eq_one.1 h1
    have haU : a ∈ Used := (mem_sdiff.1 (haEq ▸ mem_singleton_self a)).1
    refine ⟨a, ⟨haU, fun M hM hvM => (mem_sdiff.1 (haEq ▸ mem_singleton_self a)).2 (mem_filter.2 ⟨haU, M, hM, hvM⟩)⟩,
      fun b ⟨hbU, hbNot⟩ => mem_singleton.1 (haEq ▸ mem_sdiff.2 ⟨hbU, fun h => by
        obtain ⟨M, hM, hvM⟩ := (mem_filter.1 h).2; exact hbNot M hM hvM⟩)⟩
  let ancK5Pair (u v : P) : Fin 5 :=
    if h : u ∈ K5 ∧ v ∈ K5 ∧ u ≠ v then
      eU ⟨Classical.choose (hAnc_anc _ (hK5_anc u h.1 v h.2.1 h.2.2)),
        (Classical.choose_spec (hAnc_anc _ (hK5_anc u h.1 v h.2.1 h.2.2))).1⟩
    else 0
  let missAnc (v : P) : Fin 5 :=
    if h : v ∈ K5 then eU ⟨Classical.choose (hmiss_rev v h), (Classical.choose_spec (hmiss_rev v h)).1.1⟩ else 0
  let fid (u v : P) : Fin 5 := if u = y0 then missAnc v else if v = y0 then missAnc u else ancK5Pair u v
  have hfid_K5 : ∀ u ∈ K5, ∀ v ∈ K5, u ≠ v → ∀ a (haU : a ∈ Used), lineOf u v ∈ thru (Anc F L) a →
      fid u v = eU ⟨a, haU⟩ := fun u hu v hv huv a haU hMa => by
    simp only [fid, ite_eq_right (ne_of_mem_erase hu), ite_eq_right (ne_of_mem_erase hv), ancK5Pair,
      dite_eq_left (And.intro hu (And.intro hv huv))]
    congr 1; apply Subtype.ext
    have hspec := Classical.choose_spec (hAnc_anc _ (hK5_anc u hu v hv huv))
    exact hAnc_uniq _ (hK5_anc u hu v hv huv) _ a (mem_filter.1 hspec.1).1 (mem_filter.1 haU).1 (mem_thru.1 hspec.2).2 (mem_thru.1 hMa).2
  have hfid_y0 : ∀ v ∈ K5, ∀ a (haU : a ∈ Used), (∀ M ∈ AncK5 a, v ∉ M) → fid y0 v = eU ⟨a, haU⟩ := fun v hv a haU haNot => by
    simp only [fid, ite_true, missAnc, dite_eq_left hv]
    congr 1; apply Subtype.ext; exact ((Classical.choose_spec (hmiss_rev v hv)).2 a ⟨haU, haNot⟩).symm
  have hfid_anc_eU : ∀ a (haU : a ∈ Used), ∀ M ∈ thru (Anc F L) a, ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → M \ L = {u, v} →
      fid u v = eU ⟨a, haU⟩ := fun a haU M hMa u hu v hv huv hMeq => by
    have hM_line : M = lineOf u v := hlineOf_eq M (hAnc_HY M (mem_thru.1 hMa).1) u hu v hv huv hMeq
    by_cases hu0 : u = y0
    · rw [hu0] at huv hMeq ⊢
      refine hfid_y0 v (mem_erase.2 ⟨huv.symm, hv⟩) a haU (fun N hN hvN => ?_)
      have hNM : N ≠ M := fun h => ne_of_mem_erase ((mem_filter.1 hN).2 (h ▸ hMeq.symm ▸ mem_insert_self _ _)) rfl
      have hva : v ≠ a := fun h => (mem_sdiff.1 (mem_of_mem_erase hv)).2 (h ▸ (mem_filter.1 haU).1)
      exact hNM (g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hN).1).1).1 (mem_filter.1 (mem_thru.1 hMa).1).1 hva
        hvN (mem_thru.1 (mem_filter.1 hN).1).2 (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1 (mem_thru.1 hMa).2)
    by_cases hv0 : v = y0
    · rw [hv0] at huv hMeq ⊢
      rw [show fid u y0 = fid y0 u by simp [fid, hu0]]
      refine hfid_y0 u (mem_erase.2 ⟨huv, hu⟩) a haU (fun N hN huN => ?_)
      have hNM : N ≠ M := fun h => ne_of_mem_erase ((mem_filter.1 hN).2 (h ▸ hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))) rfl
      have hua : u ≠ a := fun h => (mem_sdiff.1 (mem_of_mem_erase hu)).2 (h ▸ (mem_filter.1 haU).1)
      exact hNM (g.eq (mem_filter.1 (mem_thru.1 (mem_filter.1 hN).1).1).1 (mem_filter.1 (mem_thru.1 hMa).1).1 hua
        huN (mem_thru.1 (mem_filter.1 hN).1).2 (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1 (mem_thru.1 hMa).2)
    · exact hfid_K5 u (mem_erase.2 ⟨hu0, hu⟩) v (mem_erase.2 ⟨hv0, hv⟩) huv a haU (hM_line ▸ hMa)
  refine ⟨fid, ?_, ?_, ?_, fun a haL M hMa N hNa u1 hu1 v1 hv1 huv1 hM u2 hu2 v2 hv2 huv2 hN => ?_⟩
  · intro y hy ho5; by_contra hyne
    have h6y : (thru (Anc F L) y).card + o F L y = 6 :=
      (mem_filter.1 (show y ∈ D6 F L from hD6all.symm ▸ mem_of_mem_erase hy)).2
    have hOut_le1 : (thru OutY y).card ≤ 1 := by
      apply card_le_one.2; intro M1 hM1 M2 hM2
      exact g.eq (mem_filter.1 (mem_filter.1 (mem_thru.1 hM1).1).1).1 (mem_filter.1 (mem_filter.1 (mem_thru.1 hM2).1).1).1
        hyne (mem_thru.1 hM1).2 (hstar _ (mem_thru.1 hM1).1) (mem_thru.1 hM2).2 (hstar _ (mem_thru.1 hM2).1)
    have hpair0 : ({x0, y} : Line) ∈ thru (Out F L) y :=
      mem_thru.2 ⟨s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hy)).2 (ne_of_mem_erase hy).symm, mem_insert_of_mem (mem_singleton_self _)⟩
    have hsubO : (thru (Out F L) y).erase {x0, y} ⊆ thru OutY y := fun M hM => by
      have hMO := (mem_thru.1 (mem_of_mem_erase hM)).1; have hyM := (mem_thru.1 (mem_of_mem_erase hM)).2
      refine mem_thru.2 ⟨mem_filter.2 ⟨hMO, fun z hz => mem_erase.2 ⟨fun hzx => ?_, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩, hyM⟩
      exact ne_of_mem_erase hM (g.eq (mem_filter.1 hMO).1 (mem_filter.1 (mem_thru.1 hpair0).1).1 (ne_of_mem_erase hy).symm
        (hzx ▸ (mem_sdiff.1 hz).1) hyM (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
    have hle2 : o F L y ≤ 2 := by
      have := (card_le_card hsubO).trans hOut_le1; rw [card_erase_of_mem hpair0] at this; unfold o; omega
    omega
  · intro u hu v hv
    by_cases hu0 : u = y0 <;> by_cases hv0 : v = y0
    · rw [hu0, hv0]
    · simp [fid, hu0, hv0]
    · simp [fid, hu0, hv0]
    · by_cases huv : u = v
      · rw [huv]
      · obtain ⟨a, haU, hMa⟩ := hAnc_anc _ (hK5_anc u (mem_erase.2 ⟨hu0, hu⟩) v (mem_erase.2 ⟨hv0, hv⟩) huv)
        rw [hfid_K5 u (mem_erase.2 ⟨hu0, hu⟩) v (mem_erase.2 ⟨hv0, hv⟩) huv a haU hMa,
            hfid_K5 v (mem_erase.2 ⟨hv0, hv⟩) u (mem_erase.2 ⟨hu0, hu⟩) (Ne.symm huv) a haU (hlineOf_symm u hu v hv huv ▸ hMa)]
  · intro p hp u hu v hv hpu hpv huv hEq
    by_cases hp0 : p = y0
    · rw [hp0] at hpu hpv hEq
      obtain ⟨au, ⟨hauU, hauN⟩, _⟩ := hmiss_rev u (mem_erase.2 ⟨hpu.symm, hu⟩)
      obtain ⟨av, ⟨havU, havN⟩, _⟩ := hmiss_rev v (mem_erase.2 ⟨hpv.symm, hv⟩)
      rw [hfid_y0 u (mem_erase.2 ⟨hpu.symm, hu⟩) au hauU hauN, hfid_y0 v (mem_erase.2 ⟨hpv.symm, hv⟩) av havU havN] at hEq
      have hauv : au = av := congrArg Subtype.val (eU.injective hEq); subst hauv
      obtain ⟨_, _, hwU⟩ := hmiss_ex au hauU
      exact huv ((hwU u ⟨mem_erase.2 ⟨hpu.symm, hu⟩, hauN⟩).trans (hwU v ⟨mem_erase.2 ⟨hpv.symm, hv⟩, havN⟩).symm)
    · have hpK : p ∈ K5 := mem_erase.2 ⟨hp0, hp⟩
      by_cases hu0 : u = y0
      · rw [hu0] at huv hEq
        obtain ⟨a, haU, hMa⟩ := hAnc_anc _ (hK5_anc p hpK v (mem_erase.2 ⟨huv.symm, hv⟩) hpv)
        obtain ⟨ap, ⟨hapU, hapN⟩, _⟩ := hmiss_rev p hpK
        have h1 : fid p y0 = eU ⟨ap, hapU⟩ := by rw [show fid p y0 = fid y0 p by simp [fid, hp0], hfid_y0 p hpK ap hapU hapN]
        rw [h1, hfid_K5 p hpK v (mem_erase.2 ⟨huv.symm, hv⟩) hpv a haU hMa] at hEq
        have hap_eq : ap = a := congrArg Subtype.val (eU.injective hEq); subst hap_eq
        exact hapN _ (mem_filter.2 ⟨hMa, by rw [(hlineOf p hp v hv hpv).2]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hpK; rw [mem_singleton.1 hz]; exact mem_erase.2 ⟨huv.symm, hv⟩⟩)
          (mem_sdiff.1 ((hlineOf p hp v hv hpv).2.symm ▸ mem_insert_self _ _)).1
      by_cases hv0 : v = y0
      · rw [hv0] at huv hEq
        obtain ⟨a, haU, hMa⟩ := hAnc_anc _ (hK5_anc p hpK u (mem_erase.2 ⟨huv, hu⟩) hpu)
        obtain ⟨ap, ⟨hapU, hapN⟩, _⟩ := hmiss_rev p hpK
        have h1 : fid p y0 = eU ⟨ap, hapU⟩ := by rw [show fid p y0 = fid y0 p by simp [fid, hp0], hfid_y0 p hpK ap hapU hapN]
        rw [hfid_K5 p hpK u (mem_erase.2 ⟨huv, hu⟩) hpu a haU hMa, h1] at hEq
        have hap_eq : a = ap := congrArg Subtype.val (eU.injective hEq); subst hap_eq
        exact hapN _ (mem_filter.2 ⟨hMa, by rw [(hlineOf p hp u hu hpu).2]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hpK; rw [mem_singleton.1 hz]; exact mem_erase.2 ⟨huv, hu⟩⟩)
          (mem_sdiff.1 ((hlineOf p hp u hu hpu).2.symm ▸ mem_insert_self _ _)).1
      · obtain ⟨au, hauU, hMau⟩ := hAnc_anc _ (hK5_anc p hpK u (mem_erase.2 ⟨hu0, hu⟩) hpu)
        obtain ⟨av, havU, hMav⟩ := hAnc_anc _ (hK5_anc p hpK v (mem_erase.2 ⟨hv0, hv⟩) hpv)
        rw [hfid_K5 p hpK u (mem_erase.2 ⟨hu0, hu⟩) hpu au hauU hMau, hfid_K5 p hpK v (mem_erase.2 ⟨hv0, hv⟩) hpv av havU hMav] at hEq
        have hauv : au = av := congrArg Subtype.val (eU.injective hEq); subst hauv
        have hpa : p ≠ au := fun h => (mem_sdiff.1 (mem_of_mem_erase hp)).2 (h ▸ (mem_filter.1 hauU).1)
        have hEqM : lineOf p u = lineOf p v := g.eq (mem_filter.1 (mem_thru.1 hMau).1).1 (mem_filter.1 (mem_thru.1 hMav).1).1 hpa
          (mem_sdiff.1 ((hlineOf p hp u hu hpu).2.symm ▸ mem_insert_self _ _)).1 (mem_thru.1 hMau).2
          (mem_sdiff.1 ((hlineOf p hp v hv hpv).2.symm ▸ mem_insert_self _ _)).1 (mem_thru.1 hMav).2
        have huin : u ∈ ({p, v} : Finset P) := (hlineOf p hp v hv hpv).2 ▸ hEqM ▸
          (hlineOf p hp u hu hpu).2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 huin with h | h; exact hpu h.symm; exact huv (mem_singleton.1 h)
  · have haU : a ∈ Used := mem_filter.2 ⟨haL, card_pos.2 ⟨M, hMa⟩⟩
    rw [hfid_anc_eU a haU M hMa u1 hu1 v1 hv1 huv1 hM, hfid_anc_eU a haU N hNa u2 hu2 v2 hv2 huv2 hN]

/-- Driehoeksgeval (`OutY` is een driehoek op `{t0, t1, t2}`) levert eveneens een 1-factorisatie `fid`. -/
private theorem k6_onefact_tri_fid {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0}) (hu1 : u F L = 1) (hD6all : D6 F L = univ \ L)
    (t0 t1 t2 : P) (ht0Y : t0 ∈ (univ \ L).erase x0) (ht1Y : t1 ∈ (univ \ L).erase x0) (ht2Y : t2 ∈ (univ \ L).erase x0)
    (ht01 : t0 ≠ t1) (ht02 : t0 ≠ t2) (ht12 : t1 ≠ t2)
    (htri : ∀ M ∈ (Out F L).filter (fun M => M \ L ⊆ (univ \ L).erase x0),
      M \ L = {t0, t1} ∨ M \ L = {t0, t2} ∨ M \ L = {t1, t2})
    (h01O : ∀ M ∈ Hp F L, M ≠ L → M \ L = {t0, t1} → M ∈ Out F L)
    (h02O : ∀ M ∈ Hp F L, M ≠ L → M \ L = {t0, t2} → M ∈ Out F L)
    (h12O : ∀ M ∈ Hp F L, M ≠ L → M \ L = {t1, t2} → M ∈ Out F L) :
    ∃ fid : P → P → Fin 5,
      (∀ y ∈ (univ \ L).erase x0, o F L y = 5 → y = t0) ∧
      (∀ u ∈ (univ \ L).erase x0, ∀ v ∈ (univ \ L).erase x0, fid u v = fid v u) ∧
      (∀ p ∈ (univ \ L).erase x0, ∀ u ∈ (univ \ L).erase x0, ∀ v ∈ (univ \ L).erase x0,
        p ≠ u → p ≠ v → u ≠ v → fid p u ≠ fid p v) ∧
      (∀ a ∈ L, ∀ M ∈ thru (Anc F L) a, ∀ N ∈ thru (Anc F L) a,
        ∀ u1 ∈ (univ \ L).erase x0, ∀ v1 ∈ (univ \ L).erase x0, u1 ≠ v1 → M \ L = {u1, v1} →
        ∀ u2 ∈ (univ \ L).erase x0, ∀ v2 ∈ (univ \ L).erase x0, u2 ≠ v2 → N \ L = {u2, v2} →
        fid u1 v1 = fid u2 v2) := by
  classical
  have hx0S : x0 ∈ S6 F L := hS6eq ▸ mem_singleton_self x0
  let Y : Finset P := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let HY : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ M \ L ⊆ Y)
  let OutY : Finset Line := (Out F L).filter (fun M => M \ L ⊆ Y)
  let Used : Finset P := L.filter (fun a => 0 < r F L a)
  have hUsed5 : Used.card = 5 := by
    dsimp only [Used]; unfold u at hu1
    have := card_le_card (show L.filter (fun a => 0 < r F L a) ⊆ L from filter_subset _ _); omega
  let eU : Used ≃ Fin 5 := Used.equivFin.trans (finCongr hUsed5)
  have hAnc_HY : ∀ M ∈ Anc F L, M ∈ HY := fun M hMA => by
    have h2 := two_sdiff g (mem_union_left _ hMA)
    exact mem_filter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hMA).1, Or.inr h2⟩,
      fun h => by rw [h, sdiff_self] at h2; simp at h2,
      fun z hz => mem_erase.2 ⟨fun h => s6_not_mem_anc g h6 hx0S hMA (h ▸ (mem_sdiff.1 hz).1),
        mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩
  have hHY_two : ∀ M ∈ HY, (M \ L).card = 2 := fun M hM => by
    obtain ⟨hMHp, hMne, hsub⟩ := mem_filter.1 hM
    have hge2 : 2 ≤ (M \ L).card := by
      rcases hp_cases hMHp with rfl | hA | hO; exact absurd rfl hMne
      exact two_sdiff g (mem_union_left _ hA); exact two_sdiff g (mem_union_right _ hO)
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
    exact d6_all_pairs g h6 (hD6all.symm ▸ mem_of_mem_erase (hsub hu)) hMHp hMne (mem_sdiff.1 hu).1
  have hpair_HY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ M ∈ HY, M \ L = {u, v} := fun u hu v hv huv => by
    obtain ⟨N, hNH, hNL, hNeq⟩ := d6_pair_line g h6 (hD6all.symm ▸ mem_of_mem_erase hu) (mem_sdiff.1 (mem_of_mem_erase hv)).2 huv
    refine ⟨N, mem_filter.2 ⟨hNH, hNL, by rw [hNeq]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exact hu; rw [mem_singleton.1 hz]; exact hv⟩, hNeq⟩
  let lineOf (u v : P) : Line :=
    if h : u ∈ Y ∧ v ∈ Y ∧ u ≠ v then Classical.choose (hpair_HY u h.1 v h.2.1 h.2.2) else ∅
  have hlineOf : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → lineOf u v ∈ HY ∧ lineOf u v \ L = {u, v} := fun u hu v hv huv => by
    simp only [lineOf, dite_eq_left (And.intro hu (And.intro hv huv))]; exact Classical.choose_spec (hpair_HY u hu v hv huv)
  have hlineOf_eq : ∀ M ∈ HY, ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → M \ L = {u, v} → M = lineOf u v := fun M hM u hu v hv huv hEq => by
    have hL' := hlineOf u hu v hv huv
    exact g.eq (mem_filter.1 (mem_filter.1 hM).1).1 (mem_filter.1 (mem_filter.1 hL'.1).1).1 huv
      (mem_sdiff.1 (hEq.symm ▸ mem_insert_self _ _)).1
      (mem_sdiff.1 (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_self _ _)).1
      (mem_sdiff.1 (hL'.2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hlineOf_symm : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → lineOf u v = lineOf v u := fun u hu v hv huv =>
    hlineOf_eq _ (hlineOf u hu v hv huv).1 v hv u hu huv.symm (by rw [(hlineOf u hu v hv huv).2, pair_comm])
  have hAnc_anc : ∀ M ∈ Anc F L, ∃ a ∈ Used, M ∈ thru (Anc F L) a := fun M hMA => by
    obtain ⟨a, haM, haL⟩ := not_disjoint_iff.1 (mem_filter.1 hMA).2.2.1
    exact ⟨a, mem_filter.2 ⟨haL, card_pos.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩⟩⟩, mem_thru.2 ⟨hMA, haM⟩⟩
  have hAnc_uniq : ∀ M ∈ Anc F L, ∀ a b : P, a ∈ L → b ∈ L → a ∈ M → b ∈ M → a = b := fun M hMA a b haL hbL haM hbM => by
    by_contra hne; exact (mem_filter.1 hMA).2.1 (g.eq (mem_filter.1 hMA).1 hL hne haM hbM haL hbL)
  have hdeg5 : ∀ y ∈ Y, (thru (Anc F L) y).card + (thru OutY y).card = 5 := fun y hy => by
    have h6y : (thru (Anc F L) y).card + o F L y = 6 := (mem_filter.1 (show y ∈ D6 F L from hD6all.symm ▸ mem_of_mem_erase hy)).2
    have hpair0 : ({x0, y} : Line) ∈ thru (Out F L) y :=
      mem_thru.2 ⟨s6_pair_out g hL h6 hx0S (mem_sdiff.1 (mem_of_mem_erase hy)).2 (ne_of_mem_erase hy).symm, mem_insert_of_mem (mem_singleton_self _)⟩
    have hOut_eq : thru OutY y = (thru (Out F L) y).erase {x0, y} := by
      ext M; simp only [thru, OutY, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨hMO, hsub⟩, hyM⟩
        refine ⟨fun h => ne_of_mem_erase (hsub (mem_sdiff.2 ⟨h ▸ mem_insert_self _ _, (mem_s6.1 hx0S).1⟩)) rfl, hMO, hyM⟩
      · rintro ⟨hne, hMO, hyM⟩
        refine ⟨⟨hMO, fun z hz => mem_erase.2 ⟨fun hzx => hne (g.eq (mem_filter.1 hMO).1 (mem_filter.1 (mem_thru.1 hpair0).1).1 (ne_of_mem_erase hy).symm
          (hzx ▸ (mem_sdiff.1 hz).1) hyM (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))),
          mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz).2⟩⟩⟩, hyM⟩
    have hpos : 0 < (thru (Out F L) y).card := card_pos.2 ⟨_, hpair0⟩
    rw [hOut_eq, card_erase_of_mem hpair0]; unfold o at h6y; omega
  let T : Finset P := {t0, t1, t2}
  have hTsub : T ⊆ Y := fun z hz => by
    rcases mem_insert.1 hz with rfl | hz; exact ht0Y
    rcases mem_insert.1 hz with rfl | hz; exact ht1Y; rw [mem_singleton.1 hz]; exact ht2Y
  have hT3 : T.card = 3 := by rw [card_insert_of_notMem (by simp [ht01, ht02]), card_pair ht12]
  let Z : Finset P := Y \ T
  have hZ3 : Z.card = 3 := by rw [card_sdiff_of_subset hTsub, hY6, hT3]
  have hOutY_eq : OutY = {lineOf t0 t1, lineOf t0 t2, lineOf t1 t2} := by
    ext M; constructor
    · intro hM
      have hMHY : M ∈ HY := by
        obtain ⟨hO, hsub⟩ := mem_filter.1 hM; have h2 := two_sdiff g (mem_union_right _ hO)
        exact mem_filter.2 ⟨out_subset_hp g hO, fun h => by rw [h, sdiff_self] at h2; simp at h2, hsub⟩
      rcases htri M hM with h | h | h
      · exact mem_insert.2 (Or.inl (hlineOf_eq M hMHY t0 ht0Y t1 ht1Y ht01 h))
      · exact mem_insert.2 (Or.inr (mem_insert.2 (Or.inl (hlineOf_eq M hMHY t0 ht0Y t2 ht2Y ht02 h))))
      · exact mem_insert.2 (Or.inr (mem_insert.2 (Or.inr (mem_singleton.2 (hlineOf_eq M hMHY t1 ht1Y t2 ht2Y ht12 h)))))
    · intro hM
      rcases mem_insert.1 hM with rfl | hM
      · have hL' := hlineOf t0 ht0Y t1 ht1Y ht01
        exact mem_filter.2 ⟨h01O _ (mem_filter.1 hL'.1).1 (mem_filter.1 hL'.1).2.1 hL'.2, (mem_filter.1 hL'.1).2.2⟩
      rcases mem_insert.1 hM with rfl | hM
      · have hL' := hlineOf t0 ht0Y t2 ht2Y ht02
        exact mem_filter.2 ⟨h02O _ (mem_filter.1 hL'.1).1 (mem_filter.1 hL'.1).2.1 hL'.2, (mem_filter.1 hL'.1).2.2⟩
      · rw [mem_singleton.1 hM]; have hL' := hlineOf t1 ht1Y t2 ht2Y ht12
        exact mem_filter.2 ⟨h12O _ (mem_filter.1 hL'.1).1 (mem_filter.1 hL'.1).2.1 hL'.2, (mem_filter.1 hL'.1).2.2⟩
  have hZ_noOut : ∀ z ∈ Z, (thru OutY z).card = 0 := fun z hz => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro M hM
    obtain ⟨hMO, hzM⟩ := mem_thru.1 hM
    have hzML : z ∈ M \ L := mem_sdiff.2 ⟨hzM, (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 hz).1)).2⟩
    rcases htri M hMO with h | h | h <;> rw [h] at hzML
    · rcases mem_insert.1 hzML with rfl | h'; exact (mem_sdiff.1 hz).2 (mem_insert_self _ _)
      exact (mem_sdiff.1 hz).2 (mem_singleton.1 h' ▸ mem_insert_of_mem (mem_insert_self _ _))
    · rcases mem_insert.1 hzML with rfl | h'; exact (mem_sdiff.1 hz).2 (mem_insert_self _ _)
      exact (mem_sdiff.1 hz).2 (mem_singleton.1 h' ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · rcases mem_insert.1 hzML with rfl | h'; exact (mem_sdiff.1 hz).2 (mem_insert_of_mem (mem_insert_self _ _))
      exact (mem_sdiff.1 hz).2 (mem_singleton.1 h' ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hT_degOut : ∀ t ∈ T, (thru OutY t).card = 2 := by
    have h01_ne_02 : lineOf t0 t1 ≠ lineOf t0 t2 := fun h => ht12 (by
      have : t1 ∈ ({t0, t2} : Finset P) := (hlineOf t0 ht0Y t2 ht2Y ht02).2 ▸ h ▸ (hlineOf t0 ht0Y t1 ht1Y ht01).2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 this with h1 | h1; exact absurd h1.symm ht01; exact mem_singleton.1 h1)
    have h01_ne_12 : lineOf t0 t1 ≠ lineOf t1 t2 := fun h => ht02 (by
      have : t0 ∈ ({t1, t2} : Finset P) := (hlineOf t1 ht1Y t2 ht2Y ht12).2 ▸ h ▸ (hlineOf t0 ht0Y t1 ht1Y ht01).2.symm ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h1 | h1; exact absurd h1 ht01; exact mem_singleton.1 h1)
    have h02_ne_12 : lineOf t0 t2 ≠ lineOf t1 t2 := fun h => ht01 (by
      have : t0 ∈ ({t1, t2} : Finset P) := (hlineOf t1 ht1Y t2 ht2Y ht12).2 ▸ h ▸ (hlineOf t0 ht0Y t2 ht2Y ht02).2.symm ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h1 | h1; exact h1; exact absurd (mem_singleton.1 h1) ht02)
    have hnot_t2 : t2 ∉ lineOf t0 t1 := fun h => by
      have : t2 ∈ ({t0, t1} : Finset P) := (hlineOf t0 ht0Y t1 ht1Y ht01).2 ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase ht2Y)).2⟩
      rcases mem_insert.1 this with h1 | h1; exact ht02 h1.symm; exact ht12 (mem_singleton.1 h1).symm
    have hnot_t1 : t1 ∉ lineOf t0 t2 := fun h => by
      have : t1 ∈ ({t0, t2} : Finset P) := (hlineOf t0 ht0Y t2 ht2Y ht02).2 ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase ht1Y)).2⟩
      rcases mem_insert.1 this with h1 | h1; exact ht01 h1.symm; exact ht12 (mem_singleton.1 h1)
    have hnot_t0 : t0 ∉ lineOf t1 t2 := fun h => by
      have : t0 ∈ ({t1, t2} : Finset P) := (hlineOf t1 ht1Y t2 ht2Y ht12).2 ▸ mem_sdiff.2 ⟨h, (mem_sdiff.1 (mem_of_mem_erase ht0Y)).2⟩
      rcases mem_insert.1 this with h1 | h1; exact ht01 h1; exact ht02 (mem_singleton.1 h1)
    intro t ht
    rcases mem_insert.1 ht with ht0 | ht
    · rw [ht0]
      have hEq : thru OutY t0 = {lineOf t0 t1, lineOf t0 t2} := by
        ext M; simp only [thru, mem_filter, hOutY_eq, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd h hnot_t0
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, (mem_sdiff.1 ((hlineOf t0 ht0Y t1 ht1Y ht01).2.symm ▸ mem_insert_self _ _)).1⟩
          · exact ⟨Or.inr (Or.inl rfl), (mem_sdiff.1 ((hlineOf t0 ht0Y t2 ht2Y ht02).2.symm ▸ mem_insert_self _ _)).1⟩
      rw [hEq, card_pair h01_ne_02]
    rcases mem_insert.1 ht with ht1 | ht
    · rw [ht1]
      have hEq : thru OutY t1 = {lineOf t0 t1, lineOf t1 t2} := by
        ext M; simp only [thru, mem_filter, hOutY_eq, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; exact Or.inl rfl; exact absurd h hnot_t1; exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, (mem_sdiff.1 ((hlineOf t0 ht0Y t1 ht1Y ht01).2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
          · exact ⟨Or.inr (Or.inr rfl), (mem_sdiff.1 ((hlineOf t1 ht1Y t2 ht2Y ht12).2.symm ▸ mem_insert_self _ _)).1⟩
      rw [hEq, card_pair h01_ne_12]
    · rw [mem_singleton.1 ht]
      have hEq : thru OutY t2 = {lineOf t0 t2, lineOf t1 t2} := by
        ext M; simp only [thru, mem_filter, hOutY_eq, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; exact absurd h hnot_t2; exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), (mem_sdiff.1 ((hlineOf t0 ht0Y t2 ht2Y ht02).2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
          · exact ⟨Or.inr (Or.inr rfl), (mem_sdiff.1 ((hlineOf t1 ht1Y t2 ht2Y ht12).2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
      rw [hEq, card_pair h02_ne_12]
  have hcov_card : ∀ y ∈ Y, (Used.filter (fun a => ∃ M ∈ thru (Anc F L) a, y ∈ M)).card = (thru (Anc F L) y).card := fun y hy => by
    symm; refine card_bij (fun M hM => Classical.choose (hAnc_anc M (mem_thru.1 hM).1)) ?_ ?_ ?_
    · intro M hM; have hspec := Classical.choose_spec (hAnc_anc M (mem_thru.1 hM).1)
      exact mem_filter.2 ⟨hspec.1, M, hspec.2, (mem_thru.1 hM).2⟩
    · intro M1 hM1 M2 hM2 hEq
      have h1 := Classical.choose_spec (hAnc_anc M1 (mem_thru.1 hM1).1)
      have h2 := Classical.choose_spec (hAnc_anc M2 (mem_thru.1 hM2).1)
      have hya : y ≠ Classical.choose (hAnc_anc M1 (mem_thru.1 hM1).1) := fun h =>
        (mem_sdiff.1 (mem_of_mem_erase hy)).2 (h ▸ (mem_filter.1 h1.1).1)
      exact g.eq (mem_filter.1 (mem_thru.1 hM1).1).1 (mem_filter.1 (mem_thru.1 hM2).1).1 hya
        (mem_thru.1 hM1).2 (mem_thru.1 h1.2).2 (mem_thru.1 hM2).2 (hEq ▸ (mem_thru.1 h2.2).2)
    · intro a ha; obtain ⟨haU, M, hMa, hyM⟩ := mem_filter.1 ha
      refine ⟨M, mem_thru.2 ⟨(mem_thru.1 hMa).1, hyM⟩, ?_⟩
      have hspec := Classical.choose_spec (hAnc_anc M (mem_thru.1 hMa).1)
      exact hAnc_uniq M (mem_thru.1 hMa).1 _ a (mem_filter.1 hspec.1).1 (mem_filter.1 haU).1 (mem_thru.1 hspec.2).2 (mem_thru.1 hMa).2
  have hZ_cov_all : ∀ z ∈ Z, ∀ a ∈ Used, ∃ M ∈ thru (Anc F L) a, z ∈ M := fun z hz => by
    have hc5 : (Used.filter (fun a => ∃ M ∈ thru (Anc F L) a, z ∈ M)).card = 5 := by
      rw [hcov_card z (mem_sdiff.1 hz).1]; have := hdeg5 z (mem_sdiff.1 hz).1; have := hZ_noOut z hz; omega
    have hEqU : Used.filter (fun a => ∃ M ∈ thru (Anc F L) a, z ∈ M) = Used := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro a ha
    have ha' : a ∈ Used.filter (fun a => ∃ M ∈ thru (Anc F L) a, z ∈ M) := hEqU.symm ▸ ha
    exact (mem_filter.1 ha').2
  have hpd_anc : ∀ a ∈ Used, (thru (Anc F L) a : Set Line).PairwiseDisjoint (fun M => M \ L) := fun a ha M hM N hN hne => by
    rw [Function.onFun, disjoint_left]; intro z hzM hzN
    have hza : z ≠ a := fun h => (mem_sdiff.1 hzM).2 (h ▸ (mem_filter.1 ha).1)
    exact hne (g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1 hza
      (mem_sdiff.1 hzM).1 (mem_thru.1 hM).2 (mem_sdiff.1 hzN).1 (mem_thru.1 hN).2)
  have hcov_card_anc : ∀ a ∈ Used, ((thru (Anc F L) a).biUnion (fun M => M \ L)).card = 2 * r F L a := fun a ha => by
    rw [card_biUnion (hpd_anc a ha)]
    have hcongr : ∑ M ∈ thru (Anc F L) a, (M \ L).card = ∑ _M ∈ thru (Anc F L) a, 2 :=
      sum_congr rfl fun M hM => hHY_two M (hAnc_HY M (mem_thru.1 hM).1)
    rw [hcongr, sum_const]; unfold r; change (thru (Anc F L) a).card * 2 = _; omega
  have hr_ge2 : ∀ a ∈ Used, 2 ≤ r F L a := fun a ha => by
    have hZsub : Z ⊆ (thru (Anc F L) a).biUnion (fun M => M \ L) := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := hZ_cov_all z hz a ha
      exact mem_biUnion.2 ⟨M, hMa, mem_sdiff.2 ⟨hzM, (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 hz).1)).2⟩⟩
    have := (card_le_card hZsub).trans_eq (hcov_card_anc a ha); omega
  have hcovT_R2 : ∀ a ∈ Used, r F L a = 2 → (T.filter (fun t => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card = 1 := fun a ha hra2 => by
    have hZsub : Z ⊆ (thru (Anc F L) a).biUnion (fun M => M \ L) := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := hZ_cov_all z hz a ha
      exact mem_biUnion.2 ⟨M, hMa, mem_sdiff.2 ⟨hzM, (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 hz).1)).2⟩⟩
    have hEq : T.filter (fun t => ∃ M ∈ thru (Anc F L) a, t ∈ M) = ((thru (Anc F L) a).biUnion (fun M => M \ L)) \ Z := by
      ext x; simp only [mem_filter, mem_sdiff, mem_biUnion]; constructor
      · rintro ⟨hxT, M, hMa, hxM⟩
        exact ⟨⟨M, hMa, hxM, (mem_sdiff.1 (mem_of_mem_erase (hTsub hxT))).2⟩, fun h => (mem_sdiff.1 h).2 hxT⟩
      · rintro ⟨⟨M, hMa, hxM⟩, hxnotZ⟩
        have hxY : x ∈ Y := (mem_filter.1 (hAnc_HY M (mem_thru.1 hMa).1)).2.2 (mem_sdiff.2 hxM)
        exact ⟨by by_contra h; exact hxnotZ (mem_sdiff.2 ⟨hxY, h⟩), M, hMa, hxM.1⟩
    rw [hEq, card_sdiff_of_subset hZsub, hcov_card_anc a ha, hra2, hZ3]
  let R3u := Used.filter (fun a => r F L a = 3)
  let R2u := Used.filter (fun a => r F L a = 2)
  have hUsed_split : Used = R3u ∪ R2u := by
    ext a; simp only [R3u, R2u, mem_union, mem_filter]; constructor
    · intro ha; have := hr_ge2 a ha
      have hle : r F L a ≤ 3 := by have := r_le_of_s6_card g h6 (mem_filter.1 ha).1; rw [hS6eq, card_singleton] at this; omega
      by_cases h3 : r F L a = 3; exact Or.inl ⟨ha, h3⟩; exact Or.inr ⟨ha, by omega⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hR32_disj : Disjoint R3u R2u := disjoint_left.2 fun a h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have hR3u_cov : ∀ a ∈ R3u, ∀ y ∈ Y, ∃ M ∈ thru (Anc F L) a, y ∈ M := fun a ha y hy => by
    have hsubY : (thru (Anc F L) a).biUnion (fun M => M \ L) ⊆ Y := fun z hz => by
      obtain ⟨M, hMa, hzM⟩ := mem_biUnion.1 hz; exact (mem_filter.1 (hAnc_HY M (mem_thru.1 hMa).1)).2.2 hzM
    have hEqY : (thru (Anc F L) a).biUnion (fun M => M \ L) = Y :=
      eq_of_subset_of_card_le hsubY (by rw [hcov_card_anc a (mem_filter.1 ha).1, (mem_filter.1 ha).2, hY6])
    obtain ⟨M, hMa, hyM⟩ := mem_biUnion.1 (hEqY.symm ▸ hy); exact ⟨M, hMa, (mem_sdiff.1 hyM).1⟩
  have hR2_eachT : ∀ t ∈ T, (R2u.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card + R3u.card = 3 := fun t ht => by
    have hEq : Used.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M) =
        R3u ∪ R2u.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M) := by
      ext a; simp only [mem_union, mem_filter]; constructor
      · rintro ⟨haU, hcov⟩; rcases mem_union.1 (hUsed_split ▸ haU) with h3 | h2; exact Or.inl h3; exact Or.inr ⟨h2, hcov⟩
      · rintro (h3 | ⟨h2, hcov⟩); exact ⟨(mem_filter.1 h3).1, hR3u_cov a h3 t (hTsub ht)⟩; exact ⟨(mem_filter.1 h2).1, hcov⟩
    have hc := congrArg Finset.card hEq
    rw [card_union_of_disjoint (hR32_disj.mono_right (filter_subset _ _)), hcov_card t (hTsub ht)] at hc
    have := hdeg5 t (hTsub ht); have := hT_degOut t ht; omega
  have hR32_cards : R3u.card = 2 ∧ R2u.card = 3 := by
    have hsumU : R3u.card + R2u.card = 5 := by
      have := congrArg Finset.card hUsed_split; rw [card_union_of_disjoint hR32_disj, hUsed5] at this; omega
    have hswap : ∑ t ∈ T, (R2u.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card =
        ∑ a ∈ R2u, (T.filter (fun t => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]; exact sum_comm
    have hLside : ∑ t ∈ T, (R2u.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card = 3 * (3 - R3u.card) := by
      have hcongr : ∑ t ∈ T, (R2u.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card = ∑ _t ∈ T, (3 - R3u.card) :=
        sum_congr rfl fun t ht => by have := hR2_eachT t ht; omega
      rw [hcongr, sum_const, hT3]; rfl
    have hRside : ∑ a ∈ R2u, (T.filter (fun t => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card = R2u.card := by
      have hcongr : ∑ a ∈ R2u, (T.filter (fun t => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card = ∑ _a ∈ R2u, 1 :=
        sum_congr rfl fun a ha => hcovT_R2 a (mem_filter.1 ha).1 (mem_filter.1 ha).2
      rw [hcongr, sum_const]; simp
    have h3le : R3u.card ≤ 3 := by have := hR2_eachT t0 (mem_insert_self _ _); omega
    omega
  have huniq_R2_T : ∀ t ∈ T, ∃! a ∈ R2u, ∃ M ∈ thru (Anc F L) a, t ∈ M := fun t ht => by
    have h1 : (R2u.filter (fun a => ∃ M ∈ thru (Anc F L) a, t ∈ M)).card = 1 := by have := hR2_eachT t ht; omega
    obtain ⟨a, haEq⟩ := card_eq_one.1 h1
    exact ⟨a, mem_filter.1 (haEq ▸ mem_singleton_self a), fun b hb => mem_singleton.1 (haEq ▸ mem_filter.2 hb)⟩
  let ancT (t : P) : Fin 5 :=
    if h : t ∈ T then eU ⟨Classical.choose (huniq_R2_T t h), (mem_filter.1 (Classical.choose_spec (huniq_R2_T t h)).1.1).1⟩ else 0
  let fid (u v : P) : Fin 5 :=
    if h : u ∈ Y ∧ v ∈ Y ∧ u ≠ v then
      if hA : lineOf u v ∈ Anc F L then eU ⟨Classical.choose (hAnc_anc _ hA), (Classical.choose_spec (hAnc_anc _ hA)).1⟩
      else if ({u, v} : Finset P) = {t0, t1} then ancT t2
      else if ({u, v} : Finset P) = {t0, t2} then ancT t1
      else ancT t0
    else 0
  have hfid_Anc : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ a (haU : a ∈ Used), lineOf u v ∈ thru (Anc F L) a →
      fid u v = eU ⟨a, haU⟩ := fun u hu v hv huv a haU hMa => by
    have hA := (mem_thru.1 hMa).1
    simp only [fid, dite_eq_left (And.intro hu (And.intro hv huv)), dite_eq_left hA]; congr 1; apply Subtype.ext
    have hspec := Classical.choose_spec (hAnc_anc _ hA)
    exact hAnc_uniq _ hA _ a (mem_filter.1 hspec.1).1 (mem_filter.1 haU).1 (mem_thru.1 hspec.2).2 (mem_thru.1 hMa).2
  have hnotAnc_tri : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → lineOf x y ∉ Anc F L := fun x hx y hy hxy hA => by
    have hL' := hlineOf x (hTsub hx) y (hTsub hy) hxy
    have hO : lineOf x y ∈ Out F L := by
      have hcases : ({x, y} : Finset P) = {t0, t1} ∨ ({x, y} : Finset P) = {t0, t2} ∨ ({x, y} : Finset P) = {t1, t2} := by
        rcases mem_insert.1 hx with hx0 | hx <;> rcases mem_insert.1 hy with hy0 | hy
        · exact absurd (hx0.trans hy0.symm) hxy
        · rw [hx0]
          rcases mem_insert.1 hy with hy1 | hy
          · rw [hy1]; exact Or.inl rfl
          · rw [mem_singleton.1 hy]; exact Or.inr (Or.inl rfl)
        · rw [hy0]
          rcases mem_insert.1 hx with hx1 | hx
          · rw [hx1]; exact Or.inl (pair_comm t1 t0)
          · rw [mem_singleton.1 hx]; exact Or.inr (Or.inl (pair_comm t2 t0))
        · rcases mem_insert.1 hx with hx1 | hx <;> rcases mem_insert.1 hy with hy1 | hy
          · exact absurd (hx1.trans hy1.symm) hxy
          · rw [hx1, mem_singleton.1 hy]; exact Or.inr (Or.inr rfl)
          · rw [mem_singleton.1 hx, hy1]; exact Or.inr (Or.inr (pair_comm t2 t1))
          · exact absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hxy
      rcases hcases with h | h | h
      · exact h01O _ (mem_filter.1 hL'.1).1 (mem_filter.1 hL'.1).2.1 (hL'.2.trans h)
      · exact h02O _ (mem_filter.1 hL'.1).1 (mem_filter.1 hL'.1).2.1 (hL'.2.trans h)
      · exact h12O _ (mem_filter.1 hL'.1).1 (mem_filter.1 hL'.1).2.1 (hL'.2.trans h)
    exact disjoint_left.1 anc_disjoint_out hA hO
  have hfid_out_T : ∀ x y z : P, ({x, y, z} : Finset P) = T → x ≠ y → x ≠ z → y ≠ z → fid x y = ancT z := by
    intro x y z hxyz hxy hxz hyz
    have hxT : x ∈ T := hxyz ▸ mem_insert_self _ _
    have hyT : y ∈ T := hxyz ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hzT : z ∈ T := hxyz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp only [fid, dite_eq_left (And.intro (hTsub hxT) (And.intro (hTsub hyT) hxy)),
      dite_eq_right (hnotAnc_tri x hxT y hyT hxy)]
    have hpair_eq : ({x, y} : Finset P) = T.erase z := by
      rw [← hxyz]; ext w; simp only [mem_insert, mem_singleton, mem_erase]; constructor
      · rintro (rfl | rfl); exact ⟨hxz, Or.inl rfl⟩; exact ⟨hyz, Or.inr (Or.inl rfl)⟩
      · rintro ⟨hwz, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hwz
    rcases mem_insert.1 hzT with hz0 | hzT
    · rw [hz0] at hpair_eq ⊢
      have h3 : ({x, y} : Finset P) = {t1, t2} := by
        rw [hpair_eq]; ext w; simp only [T, mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hw0, rfl | rfl | rfl⟩; exact absurd rfl hw0; exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl); exact ⟨ht01.symm, Or.inr (Or.inl rfl)⟩; exact ⟨ht02.symm, Or.inr (Or.inr rfl)⟩
      have hne1 : ({x, y} : Finset P) ≠ {t0, t1} := fun h => by
        have : t2 ∈ ({t0, t1} : Finset P) := h ▸ h3.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h' | h'; exact ht02 h'.symm; exact ht12 (mem_singleton.1 h').symm
      have hne2 : ({x, y} : Finset P) ≠ {t0, t2} := fun h => by
        have : t1 ∈ ({t0, t2} : Finset P) := h ▸ h3.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 this with h' | h'; exact ht01 h'.symm; exact ht12 (mem_singleton.1 h')
      rw [ite_eq_right hne1, ite_eq_right hne2]
    rcases mem_insert.1 hzT with hz1 | hzT
    · rw [hz1] at hpair_eq ⊢
      have h2 : ({x, y} : Finset P) = {t0, t2} := by
        rw [hpair_eq]; ext w; simp only [T, mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hw1, rfl | rfl | rfl⟩; exact Or.inl rfl; exact absurd rfl hw1; exact Or.inr rfl
        · rintro (rfl | rfl); exact ⟨ht01, Or.inl rfl⟩; exact ⟨ht12.symm, Or.inr (Or.inr rfl)⟩
      have hne1 : ({x, y} : Finset P) ≠ {t0, t1} := fun h => by
        have : t2 ∈ ({t0, t1} : Finset P) := h ▸ h2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with h' | h'; exact ht02 h'.symm; exact ht12 (mem_singleton.1 h').symm
      rw [ite_eq_right hne1, ite_eq_left h2]
    · rw [mem_singleton.1 hzT] at hpair_eq ⊢
      have h1 : ({x, y} : Finset P) = {t0, t1} := by
        rw [hpair_eq]; ext w; simp only [T, mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hw2, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hw2
        · rintro (rfl | rfl); exact ⟨ht02, Or.inl rfl⟩; exact ⟨ht12, Or.inr (Or.inl rfl)⟩
      rw [ite_eq_left h1]
  have hnotAnc_inT : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → lineOf x y ∉ Anc F L → x ∈ T ∧ y ∈ T := fun x hx y hy hxy hnotA => by
    have hL' := hlineOf x hx y hy hxy
    have hO : lineOf x y ∈ OutY := by
      rcases hp_cases (mem_filter.1 hL'.1).1 with h | hA | hO
      · exact absurd h (mem_filter.1 hL'.1).2.1
      · exact absurd hA hnotA
      · exact mem_filter.2 ⟨hO, (mem_filter.1 hL'.1).2.2⟩
    have hsubT : ({x, y} : Finset P) ⊆ T := by
      rw [← hL'.2]; rcases htri _ hO with h | h | h <;> rw [h] <;> intro w hw
      · rcases mem_insert.1 hw with rfl | hw; exact mem_insert_self _ _; rw [mem_singleton.1 hw]; exact mem_insert_of_mem (mem_insert_self _ _)
      · rcases mem_insert.1 hw with rfl | hw; exact mem_insert_self _ _; rw [mem_singleton.1 hw]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      · rcases mem_insert.1 hw with rfl | hw; exact mem_insert_of_mem (mem_insert_self _ _); rw [mem_singleton.1 hw]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨hsubT (mem_insert_self _ _), hsubT (mem_insert_of_mem (mem_singleton_self _))⟩
  refine ⟨fid, ?_, ?_, ?_, fun a haL M hMa N hNa u1 hu1 v1 hv1 huv1 hM u2 hu2 v2 hv2 huv2 hN => ?_⟩
  · intro y hy ho5
    have h6y : (thru (Anc F L) y).card + o F L y = 6 := (mem_filter.1 (show y ∈ D6 F L from hD6all.symm ▸ mem_of_mem_erase hy)).2
    have h5 := hdeg5 y hy
    have hle2 : (thru OutY y).card ≤ 2 := by by_cases hyT : y ∈ T; rw [hT_degOut y hyT]; rw [hZ_noOut y (mem_sdiff.2 ⟨hy, hyT⟩)]; omega
    omega
  · intro u hu v hv
    by_cases huv : u = v; · rw [huv]
    by_cases hA : lineOf u v ∈ Anc F L
    · obtain ⟨a, haU, hMa⟩ := hAnc_anc _ hA
      rw [hfid_Anc u hu v hv huv a haU hMa, hfid_Anc v hv u hu (Ne.symm huv) a haU (hlineOf_symm u hu v hv huv ▸ hMa)]
    · have hA' : lineOf v u ∉ Anc F L := fun h => hA (hlineOf_symm u hu v hv huv ▸ h)
      have h1 : u ∈ Y ∧ v ∈ Y ∧ u ≠ v := ⟨hu, hv, huv⟩
      have h2 : v ∈ Y ∧ u ∈ Y ∧ v ≠ u := ⟨hv, hu, Ne.symm huv⟩
      simp only [fid, dite_eq_left h1, dite_eq_left h2, dite_eq_right hA, dite_eq_right hA']
      rw [pair_comm u v]
  · intro p hp u hu v hv hpu hpv huv hEq
    by_cases hAu : lineOf p u ∈ Anc F L <;> by_cases hAv : lineOf p v ∈ Anc F L
    · obtain ⟨au, hauU, hMau⟩ := hAnc_anc _ hAu; obtain ⟨av, havU, hMav⟩ := hAnc_anc _ hAv
      rw [hfid_Anc p hp u hu hpu au hauU hMau, hfid_Anc p hp v hv hpv av havU hMav] at hEq
      have hauv : au = av := congrArg Subtype.val (eU.injective hEq); subst hauv
      have hpa : p ≠ au := fun h => (mem_sdiff.1 (mem_of_mem_erase hp)).2 (h ▸ (mem_filter.1 hauU).1)
      have hEqM : lineOf p u = lineOf p v := g.eq (mem_filter.1 (mem_thru.1 hMau).1).1 (mem_filter.1 (mem_thru.1 hMav).1).1 hpa
        (mem_sdiff.1 ((hlineOf p hp u hu hpu).2.symm ▸ mem_insert_self _ _)).1 (mem_thru.1 hMau).2
        (mem_sdiff.1 ((hlineOf p hp v hv hpv).2.symm ▸ mem_insert_self _ _)).1 (mem_thru.1 hMav).2
      have huin : u ∈ ({p, v} : Finset P) := (hlineOf p hp v hv hpv).2 ▸ hEqM ▸ (hlineOf p hp u hu hpu).2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 huin with h | h; exact hpu h.symm; exact huv (mem_singleton.1 h)
    · obtain ⟨hpT, hvT⟩ := hnotAnc_inT p hp v hv hpv hAv
      obtain ⟨au, hauU, hMau⟩ := hAnc_anc _ hAu
      have h1 : (T \ {p, v}).card = 1 := by
        rw [card_sdiff_of_subset (fun x hx => by rcases mem_insert.1 hx with rfl | hx; exact hpT; rw [mem_singleton.1 hx]; exact hvT), hT3, card_pair hpv]
      obtain ⟨w, hwEq⟩ := card_eq_one.1 h1
      have hwT := (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).1
      have hwp : w ≠ p := fun h => (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).2 (h ▸ mem_insert_self _ _)
      have hwv : w ≠ v := fun h => (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hpvw : ({p, v, w} : Finset P) = T := eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.1 hx with rfl | hx; exact hpT; rcases mem_insert.1 hx with rfl | hx; exact hvT; rw [mem_singleton.1 hx]; exact hwT)
        (by rw [hT3, card_insert_of_notMem (by simp [hpv, hwp.symm]), card_pair hwv.symm])
      rw [hfid_Anc p hp u hu hpu au hauU hMau, hfid_out_T p v w hpvw hpv hwp.symm hwv.symm] at hEq
      simp only [ancT, dite_eq_left hwT] at hEq
      have ha_eq : au = Classical.choose (huniq_R2_T w hwT) := congrArg Subtype.val (eU.injective hEq)
      have hspec := Classical.choose_spec (huniq_R2_T w hwT)
      have hauR2 : au ∈ R2u := ha_eq.symm ▸ hspec.1.1
      have h1cov := hcovT_R2 au hauU (mem_filter.1 hauR2).2
      exact hwp (card_le_one.1 (le_of_eq h1cov) w (mem_filter.2 ⟨hwT, ha_eq.symm ▸ hspec.1.2⟩)
        p (mem_filter.2 ⟨hpT, lineOf p u, hMau, (mem_sdiff.1 ((hlineOf p hp u hu hpu).2.symm ▸ mem_insert_self _ _)).1⟩))
    · obtain ⟨hpT, huT⟩ := hnotAnc_inT p hp u hu hpu hAu
      obtain ⟨av, havU, hMav⟩ := hAnc_anc _ hAv
      have h1 : (T \ {p, u}).card = 1 := by
        rw [card_sdiff_of_subset (fun x hx => by rcases mem_insert.1 hx with rfl | hx; exact hpT; rw [mem_singleton.1 hx]; exact huT), hT3, card_pair hpu]
      obtain ⟨w, hwEq⟩ := card_eq_one.1 h1
      have hwT := (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).1
      have hwp : w ≠ p := fun h => (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).2 (h ▸ mem_insert_self _ _)
      have hwu : w ≠ u := fun h => (mem_sdiff.1 (hwEq ▸ mem_singleton_self w)).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hpuw : ({p, u, w} : Finset P) = T := eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.1 hx with rfl | hx; exact hpT; rcases mem_insert.1 hx with rfl | hx; exact huT; rw [mem_singleton.1 hx]; exact hwT)
        (by rw [hT3, card_insert_of_notMem (by simp [hpu, hwp.symm]), card_pair hwu.symm])
      rw [hfid_out_T p u w hpuw hpu hwp.symm hwu.symm, hfid_Anc p hp v hv hpv av havU hMav] at hEq
      simp only [ancT, dite_eq_left hwT] at hEq
      have ha_eq : Classical.choose (huniq_R2_T w hwT) = av := congrArg Subtype.val (eU.injective hEq)
      have hspec := Classical.choose_spec (huniq_R2_T w hwT)
      have havR2 : av ∈ R2u := ha_eq ▸ hspec.1.1
      have h1cov := hcovT_R2 av havU (mem_filter.1 havR2).2
      exact hwp (card_le_one.1 (le_of_eq h1cov) w (mem_filter.2 ⟨hwT, ha_eq ▸ hspec.1.2⟩)
        p (mem_filter.2 ⟨hpT, lineOf p v, hMav, (mem_sdiff.1 ((hlineOf p hp v hv hpv).2.symm ▸ mem_insert_self _ _)).1⟩))
    · obtain ⟨hpT, huT⟩ := hnotAnc_inT p hp u hu hpu hAu
      obtain ⟨_, hvT⟩ := hnotAnc_inT p hp v hv hpv hAv
      have hpuv : ({p, u, v} : Finset P) = T := eq_of_subset_of_card_le
        (fun x hx => by rcases mem_insert.1 hx with rfl | hx; exact hpT; rcases mem_insert.1 hx with rfl | hx; exact huT; rw [mem_singleton.1 hx]; exact hvT)
        (by rw [hT3, card_insert_of_notMem (by simp [hpu, hpv]), card_pair huv])
      have hpvu : ({p, v, u} : Finset P) = T := by rw [← hpuv]; ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [hfid_out_T p u v hpuv hpu hpv huv, hfid_out_T p v u hpvu hpv hpu huv.symm] at hEq
      simp only [ancT, dite_eq_left hvT, dite_eq_left huT] at hEq
      have ha_eq : Classical.choose (huniq_R2_T v hvT) = Classical.choose (huniq_R2_T u huT) := congrArg Subtype.val (eU.injective hEq)
      have hsv := Classical.choose_spec (huniq_R2_T v hvT); have hsu := Classical.choose_spec (huniq_R2_T u huT)
      have h1cov := hcovT_R2 _ (mem_filter.1 hsu.1.1).1 (mem_filter.1 hsu.1.1).2
      exact huv (card_le_one.1 (le_of_eq h1cov) u (mem_filter.2 ⟨huT, hsu.1.2⟩) v (mem_filter.2 ⟨hvT, ha_eq ▸ hsv.1.2⟩))
  · have haU : a ∈ Used := mem_filter.2 ⟨haL, card_pos.2 ⟨M, hMa⟩⟩
    rw [hfid_Anc u1 hu1 v1 hv1 huv1 a haU (hlineOf_eq M (hAnc_HY M (mem_thru.1 hMa).1) u1 hu1 v1 hv1 huv1 hM ▸ hMa),
        hfid_Anc u2 hu2 v2 hv2 huv2 a haU (hlineOf_eq N (hAnc_HY N (mem_thru.1 hNa).1) u2 hu2 v2 hv2 huv2 hN ▸ hNa)]

/-- **Hoofdstelling van `K6OneFact`**: `|S₆| = 1`, `u = 1`, `H_Y = K₆` en geen buiten-2-matching in `Out(H_Y)`
impliceert `EFL13Completion.Colorable F`. -/
theorem k6_onefact_colorable {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h6 : L.card = 6)
    {x0 : P} (hS6eq : S6 F L = {x0}) (hu1 : u F L = 1) (hD6all : D6 F L = univ \ L)
    (hno_m2 : ∀ M1 ∈ Out F L, ∀ M2 ∈ Out F L,
      M1 \ L ⊆ (univ \ L).erase x0 → M2 \ L ⊆ (univ \ L).erase x0 → ¬ Disjoint M1 M2) :
    EFL13Completion.Colorable F := by
  classical
  have hx0S : x0 ∈ S6 F L := hS6eq ▸ mem_singleton_self x0
  let Y : Finset P := (univ \ L).erase x0
  have hY6 : Y.card = 6 := by rw [card_erase_of_mem ((filter_subset _ _) hx0S), card_outside_seven h6]
  let OutY : Finset Line := (Out F L).filter (fun M => M \ L ⊆ Y)
  have hOutY_two : ∀ M ∈ OutY, (M \ L).card = 2 := fun M hM => by
    have hO := (mem_filter.1 hM).1; have h2 := two_sdiff g (mem_union_right _ hO)
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (M \ L).card)
    exact d6_all_pairs g h6 (hD6all.symm ▸ mem_of_mem_erase ((mem_filter.1 hM).2 hu))
      (out_subset_hp g hO) (fun h => by rw [h, sdiff_self] at h2; simp at h2) (mem_sdiff.1 hu).1
  by_cases hE : OutY = ∅
  · obtain ⟨y0, hy0Y⟩ := card_pos.1 (by omega : 0 < Y.card)
    obtain ⟨fid, h1, h2, h3, h4⟩ := k6_onefact_star_fid g hL h6 hS6eq hu1 hD6all y0 hy0Y
      (fun M hM => absurd (show M ∈ OutY from hM) (by rw [hE]; exact notMem_empty M))
    exact k6_onefact_color_of_fid g hL h6 hS6eq hu1 hD6all y0 hy0Y fid h1 h2 h3 h4
  · obtain ⟨E1, hE1⟩ := nonempty_iff_ne_empty.2 hE
    obtain ⟨u1, v1, huv, hE1eq⟩ := card_eq_two.1 (hOutY_two E1 hE1)
    have huY : u1 ∈ Y := (mem_filter.1 hE1).2 (hE1eq.symm ▸ mem_insert_self _ _)
    have hvY : v1 ∈ Y := (mem_filter.1 hE1).2 (hE1eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases hall_u : ∀ M ∈ OutY, u1 ∈ M
    · obtain ⟨fid, h1, h2, h3, h4⟩ := k6_onefact_star_fid g hL h6 hS6eq hu1 hD6all u1 huY hall_u
      exact k6_onefact_color_of_fid g hL h6 hS6eq hu1 hD6all u1 huY fid h1 h2 h3 h4
    by_cases hall_v : ∀ M ∈ OutY, v1 ∈ M
    · obtain ⟨fid, h1, h2, h3, h4⟩ := k6_onefact_star_fid g hL h6 hS6eq hu1 hD6all v1 hvY hall_v
      exact k6_onefact_color_of_fid g hL h6 hS6eq hu1 hD6all v1 hvY fid h1 h2 h3 h4
    · push Not at hall_u hall_v
      obtain ⟨E2, hE2, huE2⟩ := hall_u; obtain ⟨E3, hE3, hvE3⟩ := hall_v
      have hvE2 : v1 ∈ E2 := by
        obtain ⟨p, hp1, hp2⟩ := not_disjoint_iff.1 (hno_m2 E1 (mem_filter.1 hE1).1 E2 (mem_filter.1 hE2).1 (mem_filter.1 hE1).2 (mem_filter.1 hE2).2)
        have hp1' : p ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1⟩
        rcases mem_insert.1 hp1' with h | h
        · exact absurd (h ▸ hp2) huE2
        · exact (mem_singleton.1 h) ▸ hp2
      have huE3 : u1 ∈ E3 := by
        obtain ⟨p, hp1, hp3⟩ := not_disjoint_iff.1 (hno_m2 E1 (mem_filter.1 hE1).1 E3 (mem_filter.1 hE3).1 (mem_filter.1 hE1).2 (mem_filter.1 hE3).2)
        have hp1' : p ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1⟩
        rcases mem_insert.1 hp1' with h | h
        · exact h ▸ hp3
        · exact absurd ((mem_singleton.1 h) ▸ hp3) hvE3
      obtain ⟨w1, hw2, hw3⟩ := not_disjoint_iff.1 (hno_m2 E2 (mem_filter.1 hE2).1 E3 (mem_filter.1 hE3).1 (mem_filter.1 hE2).2 (mem_filter.1 hE3).2)
      have hwL : w1 ∉ L := disjoint_left.1 (mem_filter.1 (mem_filter.1 hE2).1).2 hw2
      have hwY : w1 ∈ Y := (mem_filter.1 hE2).2 (mem_sdiff.2 ⟨hw2, hwL⟩)
      have hwu : w1 ≠ u1 := fun h => huE2 (h ▸ hw2)
      have hwv : w1 ≠ v1 := fun h => hvE3 (h ▸ hw3)
      have hE2_eq : E2 \ L = {v1, w1} := (eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hvE2, (mem_sdiff.1 (mem_of_mem_erase hvY)).2⟩
        rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw2, hwL⟩) (by rw [card_pair hwv.symm, hOutY_two E2 hE2])).symm
      have hE3_eq : E3 \ L = {u1, w1} := (eq_of_subset_of_card_le (fun z hz => by
        rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨huE3, (mem_sdiff.1 (mem_of_mem_erase huY)).2⟩
        rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hw3, hwL⟩) (by rw [card_pair hwu.symm, hOutY_two E3 hE3])).symm
      have htri : ∀ M ∈ OutY, M \ L = {u1, v1} ∨ M \ L = {u1, w1} ∨ M \ L = {v1, w1} := fun M hM => by
        obtain ⟨p1, hp1E, hp1M⟩ := not_disjoint_iff.1 (hno_m2 E1 (mem_filter.1 hE1).1 M (mem_filter.1 hM).1 (mem_filter.1 hE1).2 (mem_filter.1 hM).2)
        obtain ⟨p2, hp2E, hp2M⟩ := not_disjoint_iff.1 (hno_m2 E2 (mem_filter.1 hE2).1 M (mem_filter.1 hM).1 (mem_filter.1 hE2).2 (mem_filter.1 hM).2)
        obtain ⟨p3, hp3E, hp3M⟩ := not_disjoint_iff.1 (hno_m2 E3 (mem_filter.1 hE3).1 M (mem_filter.1 hM).1 (mem_filter.1 hE3).2 (mem_filter.1 hM).2)
        have h1' : p1 ∈ ({u1, v1} : Finset P) := hE1eq ▸ mem_sdiff.2 ⟨hp1E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE1).1).2 hp1E⟩
        have h2' : p2 ∈ ({v1, w1} : Finset P) := hE2_eq ▸ mem_sdiff.2 ⟨hp2E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE2).1).2 hp2E⟩
        have h3' : p3 ∈ ({u1, w1} : Finset P) := hE3_eq ▸ mem_sdiff.2 ⟨hp3E, disjoint_left.1 (mem_filter.1 (mem_filter.1 hE3).1).2 hp3E⟩
        have hmk : ∀ x y : P, x ∈ Y → y ∈ Y → x ≠ y → x ∈ M → y ∈ M → M \ L = {x, y} := fun x y hx hy hxy hxM hyM =>
          (eq_of_subset_of_card_le (fun z hz => by
            rcases mem_insert.1 hz with rfl | hz; exact mem_sdiff.2 ⟨hxM, (mem_sdiff.1 (mem_of_mem_erase hx)).2⟩
            rw [mem_singleton.1 hz]; exact mem_sdiff.2 ⟨hyM, (mem_sdiff.1 (mem_of_mem_erase hy)).2⟩)
            (by rw [card_pair hxy, hOutY_two M hM])).symm
        rcases mem_insert.1 h1' with h1e | h1'
        · rcases mem_insert.1 h2' with h2e | h2'
          · exact Or.inl (hmk u1 v1 huY hvY huv (h1e ▸ hp1M) (h2e ▸ hp2M))
          · exact Or.inr (Or.inl (hmk u1 w1 huY hwY hwu.symm (h1e ▸ hp1M) ((mem_singleton.1 h2') ▸ hp2M)))
        · rcases mem_insert.1 h3' with h3e | h3'
          · exact Or.inl (hmk u1 v1 huY hvY huv (h3e ▸ hp3M) ((mem_singleton.1 h1') ▸ hp1M))
          · exact Or.inr (Or.inr (hmk v1 w1 hvY hwY hwv.symm ((mem_singleton.1 h1') ▸ hp1M) ((mem_singleton.1 h3') ▸ hp3M)))
      have heqO : ∀ E ∈ OutY, ∀ x y : P, x ≠ y → E \ L = {x, y} → ∀ M ∈ Hp F L, M ≠ L → M \ L = {x, y} → M ∈ Out F L :=
        fun E hE x y hxy hEeq M hMHp _ hMeq => by
          have hME : M = E := g.eq (mem_filter.1 hMHp).1 (mem_filter.1 (mem_filter.1 hE).1).1 hxy
            (mem_sdiff.1 (hMeq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
            (mem_sdiff.1 (hEeq.symm ▸ mem_insert_self _ _)).1 (mem_sdiff.1 (hEeq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
          exact hME ▸ (mem_filter.1 hE).1
      obtain ⟨fid, h1, h2, h3, h4⟩ := k6_onefact_tri_fid g hL h6 hS6eq hu1 hD6all u1 v1 w1 huY hvY hwY huv hwu.symm hwv.symm htri
        (heqO E1 hE1 u1 v1 huv hE1eq) (heqO E3 hE3 u1 w1 hwu.symm hE3_eq) (heqO E2 hE2 v1 w1 hwv.symm hE2_eq)
      exact k6_onefact_color_of_fid g hL h6 hS6eq hu1 hD6all u1 huY fid h1 h2 h3 h4

end EFL13Rank6
