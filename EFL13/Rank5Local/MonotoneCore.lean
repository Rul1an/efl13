module
public import EFL13.Rank5Local.Assemble5
public import EFL13.Rank5Local.Space6
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

/-!
# Kerntheorema's voor de monotone `|Z| = 2`-architectuur (`MonotoneCore`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Bevat de vier volledig algemene, ruimte-onafhankelijke bouwstenen voor rang 5:
1. `color_PrZ_always`: elke bipartiete lijst met `|A_Z| ≤ 5`, `|cols1 a| ≤ 3` en `mult(c) ≤ 3`
   heeft twee disjuncte injectieve afbeeldingen `f0, f1 : A_Z → Fin 6` (bewijs via maximale
   2-matching, lagen-BFS-augmentatie en `BKW.list_edge_colouring` met 2 kleuren).
2. `hz_2star_hall`: onder `∀ M ∈ F, M.card ≤ 5`, `countL F 4 ≤ 4` en
   `countL F 5 = 1 ∨ (countL F 5 = 2 ∧ countL F 4 = 0)` is de 2-ster `H_Z \ M_0` voor élke
   buitenmatching `M_0 ⊆ H_Z ∩ Out` (met `M_0 = {L₁₂}` of `d(zᵢ) = 7 → zᵢ ∈ cov(M_0)`) geldig
   6-kleurbaar in `Fin 6` (Hall op `S₂' → Fin C`, 0 uitzonderingen).
3. `colorable_of_Z_M0_PrExtra`: combineert `c_Y`, `Pr_extra`, `color_PrZ_always`, `hz_2star_hall`
   en `assemble5` met het duivenhokprincipe in `C₁ = {1..6}` + kleur `0` op `M_0`.
4. `equitable_edge_colouring`: stelling van De Werra voor bipartiete grafen (`exists_odd_kempe_chain`
   met sterke inductie + `BKW.list_edge_colouring`).
-/

namespace EFL13Rank5
open Finset LL

/-! ## 1. Sterke-inductie-bewijs van De Werra (`equitable_edge_colouring`) -/

/-- Twee disjuncte matchings `M₁, M₂` met `|M₂| < |M₁|` bevatten een Kempe-wissel `(K₁, K₂)`
met `|K₁| = |K₂| + 1` zodat `(M₁ \ K₁) ∪ K₂` en `(M₂ \ K₂) ∪ K₁` beide matchings blijven. -/
private def IsBipMatch {α β : Type*} [DecidableEq α] [DecidableEq β] (M : Finset (α × β)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

private theorem isBipMatch_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M N : Finset (α × β)} (hM : IsBipMatch M) (hsub : N ⊆ M) : IsBipMatch N :=
  fun e he f hf hne => hM e (hsub he) f (hsub hf) hne

private theorem isBipMatch_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Finset (α × β)} {e : α × β} (hM : IsBipMatch M)
    (h1 : e.1 ∉ M.image Prod.fst) (h2 : e.2 ∉ M.image Prod.snd) :
    IsBipMatch (insert e M) := by
  intro u hu v hv hne
  rcases mem_insert.1 hu with rfl | huM <;> rcases mem_insert.1 hv with rfl | hvM
  · exact absurd rfl hne
  · exact ⟨fun h => h1 (mem_image.2 ⟨v, hvM, h.symm⟩),
           fun h => h2 (mem_image.2 ⟨v, hvM, h.symm⟩)⟩
  · exact ⟨fun h => h1 (mem_image.2 ⟨u, huM, h⟩),
           fun h => h2 (mem_image.2 ⟨u, huM, h⟩)⟩
  · exact hM u huM v hvM hne

private theorem card_image_fst_of_match {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Finset (α × β)} (hM : IsBipMatch M) : (M.image Prod.fst).card = M.card := by
  apply card_image_of_injOn
  intro e he f hf hEq
  by_contra hne
  exact (hM e he f hf hne).1 hEq

private theorem exists_odd_kempe_chain {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ n : ℕ, ∀ M₁ M₂ : Finset (α × β), M₁.card + M₂.card ≤ n →
      IsBipMatch M₁ → IsBipMatch M₂ → Disjoint M₁ M₂ → M₂.card < M₁.card →
      ∃ K₁ K₂ : Finset (α × β),
        K₁ ⊆ M₁ ∧ K₂ ⊆ M₂ ∧ K₁.card = K₂.card + 1 ∧
        IsBipMatch ((M₁ \ K₁) ∪ K₂) ∧ IsBipMatch ((M₂ \ K₂) ∪ K₁) := by
  intro n
  induction n with
  | zero => intro M₁ M₂ hn _ _ _ hlt; omega
  | succ n ih =>
    intro M₁ M₂ hn hM₁ hM₂ hdisj hlt
    have hdiff_pos : 0 < (M₁.image Prod.fst \ M₂.image Prod.fst).card := by
      have h1 := card_image_fst_of_match hM₁
      have h2 := card_image_fst_of_match hM₂
      have := card_sdiff_add_card_inter (M₁.image Prod.fst) (M₂.image Prod.fst)
      have := card_le_card (inter_subset_right (s₁ := M₁.image Prod.fst) (s₂ := M₂.image Prod.fst))
      omega
    obtain ⟨x₀, hx₀⟩ := card_pos.1 hdiff_pos
    obtain ⟨hx₀M₁, hx₀NotM₂⟩ := mem_sdiff.1 hx₀
    obtain ⟨e₀, he₀M₁, hx₀eq⟩ := mem_image.1 hx₀M₁
    rcases e₀ with ⟨x₀', y₀⟩
    dsimp only at hx₀eq; rw [hx₀eq] at he₀M₁
    by_cases hy₀M₂ : y₀ ∈ M₂.image Prod.snd
    · obtain ⟨e₁, he₁M₂, hy₀eq⟩ := mem_image.1 hy₀M₂
      rcases e₁ with ⟨x₁, y₀'⟩
      dsimp only at hy₀eq; rw [hy₀eq] at he₁M₂
      set M₁' := M₁.erase (x₀, y₀)
      set M₂' := M₂.erase (x₁, y₀)
      have hM₁'c : M₁'.card = M₁.card - 1 := card_erase_of_mem he₀M₁
      have hM₂'c : M₂'.card = M₂.card - 1 := card_erase_of_mem he₁M₂
      have hM₁' : IsBipMatch M₁' := isBipMatch_subset hM₁ (erase_subset _ _)
      have hM₂' : IsBipMatch M₂' := isBipMatch_subset hM₂ (erase_subset _ _)
      have hdisj' : Disjoint M₁' M₂' := hdisj.mono (erase_subset _ _) (erase_subset _ _)
      have hpos1 : 1 ≤ M₁.card := card_pos.2 ⟨_, he₀M₁⟩
      have hpos2 : 1 ≤ M₂.card := card_pos.2 ⟨_, he₁M₂⟩
      obtain ⟨K₁', K₂', hK₁'sub, hK₂'sub, hKcard, hA', hB'⟩ :=
        ih M₁' M₂' (by omega) hM₁' hM₂' hdisj' (by omega)
      have hx₀_not1 : x₀ ∉ M₁'.image Prod.fst := by
        intro h; obtain ⟨f, hf, hfx⟩ := mem_image.1 h
        exact (hM₁ f (mem_of_mem_erase hf) (x₀, y₀) he₀M₁ (ne_of_mem_erase hf)).1 hfx
      have hy₀_not1 : y₀ ∉ M₁'.image Prod.snd := by
        intro h; obtain ⟨f, hf, hfy⟩ := mem_image.1 h
        exact (hM₁ f (mem_of_mem_erase hf) (x₀, y₀) he₀M₁ (ne_of_mem_erase hf)).2 hfy
      have hx₀_not2 : x₀ ∉ M₂'.image Prod.fst := fun h =>
        hx₀NotM₂ (image_subset_image (erase_subset _ _) h)
      have hy₀_not2 : y₀ ∉ M₂'.image Prod.snd := by
        intro h; obtain ⟨f, hf, hfy⟩ := mem_image.1 h
        exact (hM₂ f (mem_of_mem_erase hf) (x₁, y₀) he₁M₂ (ne_of_mem_erase hf)).2 hfy
      have hx₁_not2 : x₁ ∉ M₂'.image Prod.fst := by
        intro h; obtain ⟨f, hf, hfx⟩ := mem_image.1 h
        exact (hM₂ f (mem_of_mem_erase hf) (x₁, y₀) he₁M₂ (ne_of_mem_erase hf)).1 hfx
      have hnot_e0_K1' : (x₀, y₀) ∉ K₁' := fun h => notMem_erase (x₀, y₀) M₁ (hK₁'sub h)
      have hnot_e1_K2' : (x₁, y₀) ∉ K₂' := fun h => notMem_erase (x₁, y₀) M₂ (hK₂'sub h)
      by_cases hx₁K₁ : x₁ ∈ K₁'.image Prod.fst
      · -- Ketting eindigt bij x₁: breid K₁' uit met (x₀, y₀) en K₂' met (x₁, y₀)!
        refine ⟨insert (x₀, y₀) K₁', insert (x₁, y₀) K₂',
          insert_subset he₀M₁ (hK₁'sub.trans (erase_subset _ _)),
          insert_subset he₁M₂ (hK₂'sub.trans (erase_subset _ _)),
          by rw [card_insert_of_notMem hnot_e0_K1', card_insert_of_notMem hnot_e1_K2', hKcard],
          ?_, ?_⟩
        · have hEqA : (M₁ \ insert (x₀, y₀) K₁') ∪ insert (x₁, y₀) K₂' =
              insert (x₁, y₀) ((M₁' \ K₁') ∪ K₂') := by
            ext f; simp only [mem_union, mem_sdiff, mem_insert, M₁', mem_erase]
            constructor
            · rintro (⟨hf1, hfnot⟩ | (rfl | hf2))
              · push Not at hfnot; exact Or.inr (Or.inl ⟨⟨hfnot.1, hf1⟩, hfnot.2⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hf2)
            · rintro (rfl | ⟨⟨hne, hf1⟩, hfnot⟩ | hf2)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨hf1, fun h => h.elim hne hfnot⟩
              · exact Or.inr (Or.inr hf2)
          rw [hEqA]
          refine isBipMatch_insert hA' ?_ ?_
          · intro h
            obtain ⟨f, hf, hfx⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf1 | hf2
            · obtain ⟨hfM₁, hfNotK⟩ := mem_sdiff.1 hf1
              obtain ⟨g, hgK, hgx⟩ := mem_image.1 hx₁K₁
              have hfg : f = g := by
                by_contra hne
                exact (hM₁ f (mem_of_mem_erase hfM₁) g (mem_of_mem_erase (hK₁'sub hgK)) hne).1
                  (hfx.trans hgx.symm)
              exact hfNotK (hfg ▸ hgK)
            · exact hx₁_not2 (mem_image.2 ⟨f, hK₂'sub hf2, hfx⟩)
          · intro h
            obtain ⟨f, hf, hfy⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf1 | hf2
            · exact hy₀_not1 (mem_image.2 ⟨f, (mem_sdiff.1 hf1).1, hfy⟩)
            · exact hy₀_not2 (mem_image.2 ⟨f, hK₂'sub hf2, hfy⟩)
        · have hEqB : (M₂ \ insert (x₁, y₀) K₂') ∪ insert (x₀, y₀) K₁' =
              insert (x₀, y₀) ((M₂' \ K₂') ∪ K₁') := by
            ext f; simp only [mem_union, mem_sdiff, mem_insert, M₂', mem_erase]
            constructor
            · rintro (⟨hf2, hfnot⟩ | (rfl | hf1))
              · push Not at hfnot; exact Or.inr (Or.inl ⟨⟨hfnot.1, hf2⟩, hfnot.2⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hf1)
            · rintro (rfl | ⟨⟨hne, hf2⟩, hfnot⟩ | hf1)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨hf2, fun h => h.elim hne hfnot⟩
              · exact Or.inr (Or.inr hf1)
          rw [hEqB]
          refine isBipMatch_insert hB' ?_ ?_
          · intro h; obtain ⟨f, hf, hfx⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf2 | hf1
            · exact hx₀_not2 (mem_image.2 ⟨f, (mem_sdiff.1 hf2).1, hfx⟩)
            · exact hx₀_not1 (mem_image.2 ⟨f, hK₁'sub hf1, hfx⟩)
          · intro h; obtain ⟨f, hf, hfy⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf2 | hf1
            · exact hy₀_not2 (mem_image.2 ⟨f, (mem_sdiff.1 hf2).1, hfy⟩)
            · exact hy₀_not1 (mem_image.2 ⟨f, hK₁'sub hf1, hfy⟩)
      · -- Ketting vermijdt x₁: houd K₁', K₂' direct!
        refine ⟨K₁', K₂', hK₁'sub.trans (erase_subset _ _), hK₂'sub.trans (erase_subset _ _),
          hKcard, ?_, ?_⟩
        · have hEqA : (M₁ \ K₁') ∪ K₂' = insert (x₀, y₀) ((M₁' \ K₁') ∪ K₂') := by
            ext f; simp only [mem_union, mem_sdiff, mem_insert, M₁', mem_erase]
            constructor
            · rintro (⟨hf1, hfnot⟩ | hf2)
              · by_cases hfe : f = (x₀, y₀)
                · exact Or.inl hfe
                · exact Or.inr (Or.inl ⟨⟨hfe, hf1⟩, hfnot⟩)
              · exact Or.inr (Or.inr hf2)
            · rintro (rfl | ⟨⟨_, hf1⟩, hfnot⟩ | hf2)
              · exact Or.inl ⟨he₀M₁, hnot_e0_K1'⟩
              · exact Or.inl ⟨hf1, hfnot⟩
              · exact Or.inr hf2
          rw [hEqA]
          refine isBipMatch_insert hA' ?_ ?_
          · intro h; obtain ⟨f, hf, hfx⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf1 | hf2
            · exact hx₀_not1 (mem_image.2 ⟨f, (mem_sdiff.1 hf1).1, hfx⟩)
            · exact hx₀_not2 (mem_image.2 ⟨f, hK₂'sub hf2, hfx⟩)
          · intro h; obtain ⟨f, hf, hfy⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf1 | hf2
            · exact hy₀_not1 (mem_image.2 ⟨f, (mem_sdiff.1 hf1).1, hfy⟩)
            · exact hy₀_not2 (mem_image.2 ⟨f, hK₂'sub hf2, hfy⟩)
        · have hEqB : (M₂ \ K₂') ∪ K₁' = insert (x₁, y₀) ((M₂' \ K₂') ∪ K₁') := by
            ext f; simp only [mem_union, mem_sdiff, mem_insert, M₂', mem_erase]
            constructor
            · rintro (⟨hf2, hfnot⟩ | hf1)
              · by_cases hfe : f = (x₁, y₀)
                · exact Or.inl hfe
                · exact Or.inr (Or.inl ⟨⟨hfe, hf2⟩, hfnot⟩)
              · exact Or.inr (Or.inr hf1)
            · rintro (rfl | ⟨⟨_, hf2⟩, hfnot⟩ | hf1)
              · exact Or.inl ⟨he₁M₂, hnot_e1_K2'⟩
              · exact Or.inl ⟨hf2, hfnot⟩
              · exact Or.inr hf1
          rw [hEqB]
          refine isBipMatch_insert hB' ?_ ?_
          · intro h; obtain ⟨f, hf, hfx⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf2 | hf1
            · exact hx₁_not2 (mem_image.2 ⟨f, (mem_sdiff.1 hf2).1, hfx⟩)
            · exact hx₁K₁ (mem_image.2 ⟨f, hf1, hfx⟩)
          · intro h; obtain ⟨f, hf, hfy⟩ := mem_image.1 h
            rcases mem_union.1 hf with hf2 | hf1
            · exact hy₀_not2 (mem_image.2 ⟨f, (mem_sdiff.1 hf2).1, hfy⟩)
            · exact hy₀_not1 (mem_image.2 ⟨f, hK₁'sub hf1, hfy⟩)
    · -- Geval 1: y₀ ∉ M₂.snd -> 1-rands-Kempe-wissel K₁ = {(x₀, y₀)}, K₂ = ∅!
      refine ⟨{(x₀, y₀)}, ∅, singleton_subset_iff.2 he₀M₁, empty_subset _, by simp, ?_, ?_⟩
      · simpa using isBipMatch_subset hM₁ sdiff_subset
      · simpa [union_singleton] using isBipMatch_insert hM₂ hx₀NotM₂ hy₀M₂

/-- **Stelling van De Werra (equitabele randkleuring van bipartiete grafen):**
Als `S ⊆ α × β` voldoet aan `|S| = k * |U|` en `max(degL S, degR S) ≤ |U|`, dan bestaat er een
geldige randkleuring `φ : α × β → γ` in `U` waarbij elke kleur `a ∈ U` precies `k` randen krijgt. -/
theorem equitable_edge_colouring {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Nonempty γ]
    (S : Finset (α × β)) (U : Finset γ) (k : ℕ)
    (hcard : S.card = k * U.card)
    (hdeg : ∀ e ∈ S, max (BKW.degL S e.1) (BKW.degR S e.2) ≤ U.card) :
    ∃ φ : α × β → γ,
      (∀ e ∈ S, φ e ∈ U) ∧
      (∀ e ∈ S, ∀ f ∈ S, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → φ e ≠ φ f) ∧
      (∀ a ∈ U, (S.filter (fun e => φ e = a)).card = k) := by
  classical
  -- Stap 1: uitgangskleuring via BKW.list_edge_colouring!
  obtain ⟨φ₀, hφ₀U, hφ₀p⟩ := BKW.list_edge_colouring S (fun _ => U) hdeg
  let Proper (ψ : S → U) : Prop :=
    ∀ e f : S, e ≠ f → (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → ψ e ≠ ψ f
  let cnt (ψ : S → U) (a : U) : ℕ := (univ.filter (fun e : S => ψ e = a)).card
  let Φ (ψ : S → U) : ℕ := ∑ a : U, ((cnt ψ a - k) ^ 2 + (k - cnt ψ a) ^ 2)
  let Good : Finset (S → U) := univ.filter Proper
  have hGood_ne : Good.Nonempty := by
    refine ⟨fun e => ⟨φ₀ e.val, hφ₀U e.val e.property⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    intro e f hne hadj hEq
    exact hφ₀p e.val e.property f.val f.property (fun h => hne (Subtype.ext h)) hadj
      (congrArg Subtype.val hEq)
  obtain ⟨ψ, hψG, hψmin⟩ := exists_min_image Good Φ hGood_ne
  have hψp : Proper ψ := (mem_filter.1 hψG).2
  have hsum_cnt : ∑ a : U, cnt ψ a = k * U.card := by
    have hpart : ∑ a : U, cnt ψ a = (univ : Finset S).card := by
      rw [← card_biUnion]
      · congr 1; ext e; simp
      · intro a _ b _ hne; rw [Function.onFun, disjoint_left]
        intro e h1 h2; exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    rw [hpart, card_univ, Fintype.card_coe, hcard]
  have heq_all : ∀ a : U, cnt ψ a = k := by
    by_contra hnot
    push Not at hnot
    -- Omdat ∑ cnt ψ a = k * |U|, bestaat er a₁ met cnt > k en a₂ met cnt < k!
    have hex1 : ∃ a₁ : U, k < cnt ψ a₁ := by
      by_contra hle; push Not at hle
      obtain ⟨a₀, ha₀ne⟩ := hnot
      have ha₀lt : cnt ψ a₀ < k := by have := hle a₀; omega
      have hlt : ∑ a : U, cnt ψ a < ∑ _a : U, k :=
        sum_lt_sum (fun a _ => hle a) ⟨a₀, mem_univ a₀, ha₀lt⟩
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm, hsum_cnt] at hlt
      exact lt_irrefl _ hlt
    have hex2 : ∃ a₂ : U, cnt ψ a₂ < k := by
      by_contra hge; push Not at hge
      obtain ⟨a₀, ha₀ne⟩ := hnot
      have ha₀gt : k < cnt ψ a₀ := by have := hge a₀; omega
      have hgt : ∑ _a : U, k < ∑ a : U, cnt ψ a :=
        sum_lt_sum (fun a _ => hge a) ⟨a₀, mem_univ a₀, ha₀gt⟩
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm, hsum_cnt] at hgt
      exact lt_irrefl _ hgt
    obtain ⟨a₁, ha₁⟩ := hex1
    obtain ⟨a₂, ha₂⟩ := hex2
    have ha12 : a₁ ≠ a₂ := fun h => by rw [h] at ha₁; omega
    let M₁ : Finset (α × β) := (univ.filter (fun e : S => ψ e = a₁)).image Subtype.val
    let M₂ : Finset (α × β) := (univ.filter (fun e : S => ψ e = a₂)).image Subtype.val
    have hM₁c : M₁.card = cnt ψ a₁ :=
      card_image_of_injOn (fun e _ f _ h => Subtype.ext h)
    have hM₂c : M₂.card = cnt ψ a₂ :=
      card_image_of_injOn (fun e _ f _ h => Subtype.ext h)
    have hM₁m : IsBipMatch M₁ := by
      intro e he f hf hne
      obtain ⟨e', he', rfl⟩ := mem_image.1 he
      obtain ⟨f', hf', rfl⟩ := mem_image.1 hf
      have hne' : e' ≠ f' := fun h => hne (congrArg Subtype.val h)
      have h := fun hadj => hψp e' f' hne' hadj ((mem_filter.1 he').2.trans (mem_filter.1 hf').2.symm)
      exact ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
    have hM₂m : IsBipMatch M₂ := by
      intro e he f hf hne
      obtain ⟨e', he', rfl⟩ := mem_image.1 he
      obtain ⟨f', hf', rfl⟩ := mem_image.1 hf
      have hne' : e' ≠ f' := fun h => hne (congrArg Subtype.val h)
      have h := fun hadj => hψp e' f' hne' hadj ((mem_filter.1 he').2.trans (mem_filter.1 hf').2.symm)
      exact ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
    have hdisj : Disjoint M₁ M₂ := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨e1, he1, rfl⟩ := mem_image.1 h1
      obtain ⟨e2, he2, heq⟩ := mem_image.1 h2
      have := Subtype.ext heq; subst this
      exact ha12 ((mem_filter.1 he1).2.symm.trans (mem_filter.1 he2).2)
    obtain ⟨K₁, K₂, hK₁sub, hK₂sub, hKcard, hA', hB'⟩ :=
      exists_odd_kempe_chain (M₁.card + M₂.card) M₁ M₂ le_rfl hM₁m hM₂m hdisj (by omega)
    let ψ' : S → U := fun e =>
      if e.val ∈ K₁ then a₂ else if e.val ∈ K₂ then a₁ else ψ e
    have hK_disj : Disjoint K₁ K₂ := hdisj.mono hK₁sub hK₂sub
    have hM₁_iff : ∀ e : S, e.val ∈ M₁ ↔ ψ e = a₁ := fun e => by
      simp only [M₁, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨e', he', h⟩ => by cases Subtype.ext h; exact he', fun h => ⟨e, h, rfl⟩⟩
    have hM₂_iff : ∀ e : S, e.val ∈ M₂ ↔ ψ e = a₂ := fun e => by
      simp only [M₂, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨e', he', h⟩ => by cases Subtype.ext h; exact he', fun h => ⟨e, h, rfl⟩⟩
    have hψ'p : Proper ψ' := by
      intro e f hne hadj hEq
      have hneV : e.val ≠ f.val := fun h => hne (Subtype.ext h)
      by_cases h1 : ψ' e = a₁
      · have heA : e.val ∈ (M₁ \ K₁) ∪ K₂ := by
          simp only [ψ'] at h1
          by_cases hk1 : e.val ∈ K₁
          · simp only [hk1, ↓reduceIte] at h1; exact absurd h1.symm ha12
          · by_cases hk2 : e.val ∈ K₂
            · exact mem_union_right _ hk2
            · simp only [hk1, hk2, ↓reduceIte] at h1
              exact mem_union_left _ (mem_sdiff.2 ⟨(hM₁_iff e).2 h1, hk1⟩)
        have hfA : f.val ∈ (M₁ \ K₁) ∪ K₂ := by
          have hf1 : ψ' f = a₁ := hEq.symm.trans h1
          simp only [ψ'] at hf1
          by_cases hk1 : f.val ∈ K₁
          · simp only [hk1, ↓reduceIte] at hf1; exact absurd hf1.symm ha12
          · by_cases hk2 : f.val ∈ K₂
            · exact mem_union_right _ hk2
            · simp only [hk1, hk2, ↓reduceIte] at hf1
              exact mem_union_left _ (mem_sdiff.2 ⟨(hM₁_iff f).2 hf1, hk1⟩)
        have h := hA' e.val heA f.val hfA hneV
        exact hadj.elim h.1 h.2
      · by_cases h2 : ψ' e = a₂
        · have heB : e.val ∈ (M₂ \ K₂) ∪ K₁ := by
            simp only [ψ'] at h2
            by_cases hk1 : e.val ∈ K₁
            · exact mem_union_right _ hk1
            · by_cases hk2 : e.val ∈ K₂
              · simp only [hk1, hk2, ↓reduceIte] at h2; exact absurd h2 ha12
              · simp only [hk1, hk2, ↓reduceIte] at h2
                exact mem_union_left _ (mem_sdiff.2 ⟨(hM₂_iff e).2 h2, hk2⟩)
          have hfB : f.val ∈ (M₂ \ K₂) ∪ K₁ := by
            have hf2 : ψ' f = a₂ := hEq.symm.trans h2
            simp only [ψ'] at hf2
            by_cases hk1 : f.val ∈ K₁
            · exact mem_union_right _ hk1
            · by_cases hk2 : f.val ∈ K₂
              · simp only [hk1, hk2, ↓reduceIte] at hf2; exact absurd hf2 ha12
              · simp only [hk1, hk2, ↓reduceIte] at hf2
                exact mem_union_left _ (mem_sdiff.2 ⟨(hM₂_iff f).2 hf2, hk2⟩)
          have h := hB' e.val heB f.val hfB hneV
          exact hadj.elim h.1 h.2
        · have heK1 : e.val ∉ K₁ := fun h => h2 (by simp [ψ', h])
          have heK2 : e.val ∉ K₂ := fun h => h1 (by simp [ψ', heK1, h])
          have hfK1 : f.val ∉ K₁ := fun h => h2 (hEq.trans (by simp [ψ', h]))
          have hfK2 : f.val ∉ K₂ := fun h => h1 (hEq.trans (by simp [ψ', hfK1, h]))
          simp only [ψ', heK1, heK2, hfK1, hfK2, ↓reduceIte] at hEq
          exact hψp e f hne hadj hEq
    -- Bereken cnt ψ' a voor a₁, a₂ en alle overige a!
    have hcnt1 : cnt ψ' a₁ = cnt ψ a₁ - 1 := by
      have hImg : (univ.filter (fun e : S => ψ' e = a₁)).image Subtype.val = (M₁ \ K₁) ∪ K₂ := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        constructor
        · rintro ⟨e, he, rfl⟩
          simp only [ψ'] at he
          by_cases hk1 : e.val ∈ K₁
          · simp only [hk1, ↓reduceIte] at he; exact absurd he.symm ha12
          · by_cases hk2 : e.val ∈ K₂
            · exact Or.inr hk2
            · simp only [hk1, hk2, ↓reduceIte] at he
              exact Or.inl ⟨(hM₁_iff e).2 he, hk1⟩
        · rintro (⟨hx1, hxk1⟩ | hxk2)
          · obtain ⟨e, he, rfl⟩ := mem_image.1 hx1
            have hxk2 : e.val ∉ K₂ := fun h => disjoint_left.1 hdisj hx1 (hK₂sub h)
            exact ⟨e, by simp [ψ', hxk1, hxk2, (mem_filter.1 he).2], rfl⟩
          · obtain ⟨e, _, rfl⟩ := mem_image.1 (hK₂sub hxk2)
            have hxk1 : e.val ∉ K₁ := fun h => disjoint_left.1 hK_disj h hxk2
            exact ⟨e, by simp [ψ', hxk1, hxk2], rfl⟩
      have hc := card_image_of_injOn (s := univ.filter (fun e : S => ψ' e = a₁))
        (f := Subtype.val) (fun e _ f _ h => Subtype.ext h)
      rw [hImg, card_union_of_disjoint (hdisj.mono sdiff_subset hK₂sub),
          card_sdiff_of_subset hK₁sub, hM₁c] at hc
      have hcnt_def : cnt ψ' a₁ = (univ.filter (fun e : S => ψ' e = a₁)).card := rfl
      have hle : K₁.card ≤ cnt ψ a₁ := hM₁c ▸ card_le_card hK₁sub
      omega
    have hcnt2 : cnt ψ' a₂ = cnt ψ a₂ + 1 := by
      have hImg : (univ.filter (fun e : S => ψ' e = a₂)).image Subtype.val = (M₂ \ K₂) ∪ K₁ := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
        constructor
        · rintro ⟨e, he, rfl⟩
          simp only [ψ'] at he
          by_cases hk1 : e.val ∈ K₁
          · exact Or.inr hk1
          · by_cases hk2 : e.val ∈ K₂
            · simp only [hk1, hk2, ↓reduceIte] at he; exact absurd he ha12
            · simp only [hk1, hk2, ↓reduceIte] at he
              exact Or.inl ⟨(hM₂_iff e).2 he, hk2⟩
        · rintro (⟨hx2, hxk2⟩ | hxk1)
          · obtain ⟨e, he, rfl⟩ := mem_image.1 hx2
            have hxk1 : e.val ∉ K₁ := fun h => disjoint_left.1 hdisj (hK₁sub h) hx2
            exact ⟨e, by simp [ψ', hxk1, hxk2, (mem_filter.1 he).2], rfl⟩
          · obtain ⟨e, _, rfl⟩ := mem_image.1 (hK₁sub hxk1)
            exact ⟨e, by simp [ψ', hxk1], rfl⟩
      have hc := card_image_of_injOn (s := univ.filter (fun e : S => ψ' e = a₂))
        (f := Subtype.val) (fun e _ f _ h => Subtype.ext h)
      rw [hImg, card_union_of_disjoint (hdisj.symm.mono sdiff_subset hK₁sub),
          card_sdiff_of_subset hK₂sub, hM₂c] at hc
      have hcnt_def : cnt ψ' a₂ = (univ.filter (fun e : S => ψ' e = a₂)).card := rfl
      have hle : K₂.card ≤ cnt ψ a₂ := hM₂c ▸ card_le_card hK₂sub
      omega
    have hcnt_other : ∀ a : U, a ≠ a₁ → a ≠ a₂ → cnt ψ' a = cnt ψ a := by
      intro a h1 h2; unfold cnt; congr 1; ext e
      simp only [mem_filter, mem_univ, true_and, ψ']
      by_cases hk1 : e.val ∈ K₁
      · simp only [hk1, ↓reduceIte, Ne.symm h2, false_iff]
        intro h; exact h1 ((hM₁_iff e).1 (hK₁sub hk1) ▸ h.symm)
      · by_cases hk2 : e.val ∈ K₂
        · simp only [hk1, hk2, ↓reduceIte, Ne.symm h1, false_iff]
          intro h; exact h2 ((hM₂_iff e).1 (hK₂sub hk2) ▸ h.symm)
        · simp [hk1, hk2]
    have hltΦ : Φ ψ' < Φ ψ := by
      let term (f : S → U) (a : U) : ℕ := (cnt f a - k) ^ 2 + (k - cnt f a) ^ 2
      have hΦ1 : Φ ψ' = ∑ a : U, term ψ' a := rfl
      have hΦ2 : Φ ψ = ∑ a : U, term ψ a := rfl
      have h1 := add_sum_erase univ (term ψ') (mem_univ a₁)
      have h2 := add_sum_erase (univ.erase a₁) (term ψ') (mem_erase.2 ⟨ha12.symm, mem_univ a₂⟩)
      have h3 := add_sum_erase univ (term ψ) (mem_univ a₁)
      have h4 := add_sum_erase (univ.erase a₁) (term ψ) (mem_erase.2 ⟨ha12.symm, mem_univ a₂⟩)
      have hrest : ∑ a ∈ (univ.erase a₁).erase a₂, term ψ' a =
          ∑ a ∈ (univ.erase a₁).erase a₂, term ψ a :=
        sum_congr rfl fun a ha => by
          dsimp only [term]
          rw [hcnt_other a (ne_of_mem_erase (mem_of_mem_erase ha)) (ne_of_mem_erase ha)]
      have ht1 : term ψ' a₁ < term ψ a₁ := by
        dsimp only [term]; rw [hcnt1]
        have hzero1 : k - (cnt ψ a₁ - 1) = 0 := by omega
        have hzero2 : k - cnt ψ a₁ = 0 := by omega
        rw [hzero1, hzero2]
        have hlt' : cnt ψ a₁ - 1 - k < cnt ψ a₁ - k := by omega
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Nat.pow_lt_pow_left hlt' (by omega)
      have ht2 : term ψ' a₂ < term ψ a₂ := by
        dsimp only [term]; rw [hcnt2]
        have hzero1 : cnt ψ a₂ + 1 - k = 0 := by omega
        have hzero2 : cnt ψ a₂ - k = 0 := by omega
        rw [hzero1, hzero2]
        have hlt' : k - (cnt ψ a₂ + 1) < k - cnt ψ a₂ := by omega
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact Nat.pow_lt_pow_left hlt' (by omega)
      rw [hΦ1, hΦ2]; omega
    have hmin := hψmin ψ' (mem_filter.2 ⟨mem_univ _, hψ'p⟩)
    omega
  -- Pak ψ terug uit naar α × β → γ!
  by_cases hUemp : U = ∅
  · subst hUemp
    have hSemp : S = ∅ := card_eq_zero.1 (by simpa using hcard)
    subst hSemp
    exact ⟨fun _ => Classical.arbitrary γ, by simp, by simp, by simp⟩
  · obtain ⟨u₀, hu₀⟩ := nonempty_iff_ne_empty.2 hUemp
    refine ⟨fun e => if h : e ∈ S then (ψ ⟨e, h⟩).val else u₀, ?_, ?_, ?_⟩
    · intro e he; simp only [dite_eq_left he]; exact (ψ ⟨e, he⟩).property
    · intro e he f hf hne hadj hEq
      simp only [dite_eq_left he, dite_eq_left hf] at hEq
      exact hψp ⟨e, he⟩ ⟨f, hf⟩ (fun h => hne (congrArg Subtype.val h)) hadj (Subtype.ext hEq)
    · intro a ha
      have hEq : (S.filter (fun e => (if h : e ∈ S then (ψ ⟨e, h⟩).val else u₀) = a)) =
          (univ.filter (fun e : S => ψ e = ⟨a, ha⟩)).image Subtype.val := by
        ext e; simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨heS, hEq⟩
          simp only [dite_eq_left heS] at hEq
          exact ⟨⟨e, heS⟩, Subtype.ext hEq, rfl⟩
        · rintro ⟨⟨e', he'⟩, hψe, rfl⟩
          exact ⟨he', by simp only [dite_eq_left he']; exact congrArg Subtype.val hψe⟩
      rw [hEq, card_image_of_injOn (fun e _ f _ h => Subtype.ext h)]
      exact heq_all ⟨a, ha⟩

/-! ## 2. Universele `Pr_Z`-stelling (`color_PrZ_always`) -/

/-- Voor elke verzameling `A ⊆ L` (`|A| ≤ 5`) en verboden kleuren `cols1 : P → Finset (Fin 6)` met
`|cols1 a| ≤ 3` voor elke `a ∈ A` en `|{a ∈ A : c ∈ cols1 a}| ≤ 3` voor elke `c : Fin 6`, bestaan
twee disjuncte injectieve afbeeldingen `f0, f1 : P → Fin 6` buiten `cols1`. -/
theorem color_PrZ_always {A : Finset P} (hA5 : A.card ≤ 5)
    (cols1 : P → Finset (Fin 6))
    (hdegA : ∀ a ∈ A, (cols1 a).card ≤ 3)
    (hdegC : ∀ c : Fin 6, (A.filter (fun a => c ∈ cols1 a)).card ≤ 3) :
    ∃ f0 f1 : P → Fin 6,
      (∀ a ∈ A, f0 a ∉ cols1 a ∧ f1 a ∉ cols1 a ∧ f0 a ≠ f1 a) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → f0 a ≠ f0 b) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → f1 a ≠ f1 b) := by
  classical
  let G : Finset (P × Fin 6) := (A ×ˢ univ).filter (fun e => e.2 ∉ cols1 e.1)
  let Valid (H : Finset (P × Fin 6)) : Prop :=
    H ⊆ G ∧ (∀ a ∈ A, BKW.degL H a ≤ 2) ∧ (∀ c : Fin 6, BKW.degR H c ≤ 2)
  have hEmptyV : Valid ∅ := ⟨empty_subset _, fun _ _ => by simp [BKW.degL], fun _ => by simp [BKW.degR]⟩
  have hNE : (G.powerset.filter Valid).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), hEmptyV⟩⟩
  obtain ⟨H, hHV, hHmax⟩ := exists_max_image (G.powerset.filter Valid) card hNE
  obtain ⟨hHsub, hHL2, hHR2⟩ := (mem_filter.1 hHV).2
  -- Bewijs dat degL H a = 2 voor elke a ∈ A!
  have hHL_eq2 : ∀ a ∈ A, BKW.degL H a = 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀A, ha₀ne⟩ := hnot
    have ha₀lt : BKW.degL H a₀ ≤ 1 := by have := hHL2 a₀ ha₀A; omega
    -- Lagen-BFS (RA n, RC n) vanaf a₀ in de alternerende graaf van (G, H).
    let bfs : ℕ → Finset P × Finset (Fin 6) :=
      Nat.rec ({a₀}, ∅) fun _ p =>
        let rc' := p.2 ∪ univ.filter (fun c => ∃ a ∈ p.1, (a, c) ∈ G \ H)
        (p.1 ∪ A.filter (fun a => ∃ c ∈ rc', (a, c) ∈ H), rc')
    let RA (n : ℕ) : Finset P := (bfs n).1
    let RC (n : ℕ) : Finset (Fin 6) := (bfs n).2
    have hRC_step : ∀ n, RC (n + 1) = RC n ∪ univ.filter (fun c => ∃ a ∈ RA n, (a, c) ∈ G \ H) :=
      fun _ => rfl
    have hRA_step : ∀ n, RA (n + 1) = RA n ∪ A.filter (fun a => ∃ c ∈ RC (n + 1), (a, c) ∈ H) :=
      fun _ => rfl
    have hRA_sub : ∀ n, RA n ⊆ A := by
      intro n; induction n with
      | zero => exact singleton_subset_iff.2 ha₀A
      | succ n ih => rw [hRA_step]; exact union_subset ih (filter_subset _ _)
    have hRA_mono : ∀ n, RA n ⊆ RA (n + 1) := fun n => by rw [hRA_step]; exact subset_union_left
    have hRC_mono : ∀ n, RC n ⊆ RC (n + 1) := fun n => by rw [hRC_step]; exact subset_union_left
    have hRA_mono_le : ∀ {m n}, m ≤ n → RA m ⊆ RA n := by
      intro m n hle; induction hle with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans (hRA_mono _)
    have hRC_mono_le : ∀ {m n}, m ≤ n → RC m ⊆ RC n := by
      intro m n hle; induction hle with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans (hRC_mono _)
    -- Augmentatie-lemma: een c ∈ RC n met degR H c ≤ 1 levert een geldig H' met |H'| = |H| + 1!
    -- Bouw inductief een alternerend pad in strikt dalende disjuncte BFS-lagen!
    have hpath_aug : ∀ (n : ℕ) (c : Fin 6), c ∈ RC (n + 1) → c ∉ RC n →
        ∃ (Padd Pdel : Finset (P × Fin 6)),
          Padd ⊆ G \ H ∧ Pdel ⊆ H ∧ Padd.card = Pdel.card + 1 ∧
          (∀ a ∈ A, a ≠ a₀ → BKW.degL Padd a = BKW.degL Pdel a) ∧
          BKW.degL Padd a₀ = BKW.degL Pdel a₀ + 1 ∧
          (∀ c' : Fin 6, c' ≠ c → BKW.degR Padd c' = BKW.degR Pdel c') ∧
          BKW.degR Padd c = BKW.degR Pdel c + 1 ∧
          (∀ e ∈ Padd, e.1 ∈ RA n ∧ e.2 ∈ RC (n + 1)) ∧
          (∀ e ∈ Pdel, e.1 ∈ RA n ∧ e.2 ∈ RC n) := by
      intro n
      induction n with
      | zero =>
        intro c hc1 hc0
        have hc1' := hc1
        rw [hRC_step 0, mem_union] at hc1'
        obtain ⟨_, a, ha0, hac⟩ := mem_filter.1 (hc1'.resolve_left hc0)
        have haEq : a = a₀ := mem_singleton.1 ha0
        rw [haEq] at hac
        refine ⟨{(a₀, c)}, ∅, singleton_subset_iff.2 hac, empty_subset _, by simp,
          fun x _ hne => by simp [BKW.degL, Ne.symm hne],
          by simp [BKW.degL, filter_singleton],
          fun c' hne => by simp [BKW.degR, Ne.symm hne],
          by simp [BKW.degR, filter_singleton],
          fun e he => by rw [mem_singleton.1 he]; exact ⟨mem_singleton_self a₀, hc1⟩,
          by simp⟩
      | succ n ih =>
        intro c hc2 hc1
        have hc2' := hc2
        rw [hRC_step (n + 1), mem_union] at hc2'
        obtain ⟨_, a, ha1, hac⟩ := mem_filter.1 (hc2'.resolve_left hc1)
        have ha_not0 : a ∉ RA n := fun ha0 =>
          hc1 (by rw [hRC_step n]; exact mem_union_right _ (mem_filter.2 ⟨mem_univ c, a, ha0, hac⟩))
        have ha1' := ha1
        rw [hRA_step n, mem_union] at ha1'
        obtain ⟨haA, c₁, hc₁1, ha_c1⟩ := mem_filter.1 (ha1'.resolve_left ha_not0)
        have hc₁_not0 : c₁ ∉ RC n := fun hc0 => by
          cases n with
          | zero => exact notMem_empty c₁ hc0
          | succ m =>
            exact ha_not0 (by rw [hRA_step m]; exact mem_union_right _ (mem_filter.2 ⟨haA, c₁, hc0, ha_c1⟩))
        obtain ⟨Padd, Pdel, hPadd_sub, hPdel_sub, hPcard, hLne, hLa0, hRne, hRc1, hPadd_lay, hPdel_lay⟩ :=
          ih c₁ hc₁1 hc₁_not0
        have ha_ne_a0 : a ≠ a₀ := fun h => ha_not0 (h ▸ hRA_mono_le (Nat.zero_le n) (mem_singleton_self a₀))
        have hc_ne_c1 : c ≠ c₁ := fun h => hc1 (h ▸ hc₁1)
        have hnot_ac_Padd : (a, c) ∉ Padd := fun h => ha_not0 (hPadd_lay _ h).1
        have hnot_ac1_Pdel : (a, c₁) ∉ Pdel := fun h => ha_not0 (hPdel_lay _ h).1
        have hPadd_degL_a : BKW.degL Padd a = 0 := by
          unfold BKW.degL; rw [card_eq_zero, filter_eq_empty_iff]
          intro e he h1; exact ha_not0 (h1 ▸ (hPadd_lay e he).1)
        have hPdel_degL_a : BKW.degL Pdel a = 0 := by
          unfold BKW.degL; rw [card_eq_zero, filter_eq_empty_iff]
          intro e he h1; exact ha_not0 (h1 ▸ (hPdel_lay e he).1)
        have hPadd_degR_c : BKW.degR Padd c = 0 := by
          unfold BKW.degR; rw [card_eq_zero, filter_eq_empty_iff]
          intro e he h2; exact hc1 (h2 ▸ (hPadd_lay e he).2)
        have hPdel_degR_c : BKW.degR Pdel c = 0 := by
          unfold BKW.degR; rw [card_eq_zero, filter_eq_empty_iff]
          intro e he h2; exact hc1 (hRC_mono n (h2 ▸ (hPdel_lay e he).2))
        have hdegL_ins : ∀ (S : Finset (P × Fin 6)) (e : P × Fin 6) (x : P), e ∉ S →
            BKW.degL (insert e S) x = BKW.degL S x + (if e.1 = x then 1 else 0) := by
          intro S e x hnot; unfold BKW.degL
          rw [filter_insert]; split_ifs with h
          · rw [card_insert_of_notMem (fun hm => hnot (mem_filter.1 hm).1)]
          · omega
        have hdegR_ins : ∀ (S : Finset (P × Fin 6)) (e : P × Fin 6) (y : Fin 6), e ∉ S →
            BKW.degR (insert e S) y = BKW.degR S y + (if e.2 = y then 1 else 0) := by
          intro S e y hnot; unfold BKW.degR
          rw [filter_insert]; split_ifs with h
          · rw [card_insert_of_notMem (fun hm => hnot (mem_filter.1 hm).1)]
          · omega
        refine ⟨insert (a, c) Padd, insert (a, c₁) Pdel,
          insert_subset hac hPadd_sub, insert_subset ha_c1 hPdel_sub,
          by rw [card_insert_of_notMem hnot_ac_Padd, card_insert_of_notMem hnot_ac1_Pdel, hPcard],
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hxA hxne
          rw [hdegL_ins _ _ _ hnot_ac_Padd, hdegL_ins _ _ _ hnot_ac1_Pdel]
          dsimp only; rw [hLne x hxA hxne]
        · rw [hdegL_ins _ _ _ hnot_ac_Padd, hdegL_ins _ _ _ hnot_ac1_Pdel]
          dsimp only; simp only [ha_ne_a0, ↓reduceIte]; omega
        · intro y hyc
          rw [hdegR_ins _ _ _ hnot_ac_Padd, hdegR_ins _ _ _ hnot_ac1_Pdel]
          dsimp only; simp only [Ne.symm hyc, ↓reduceIte, add_zero]
          by_cases hy1 : y = c₁
          · subst hy1; simp only [↓reduceIte]; exact hRc1
          · simp only [Ne.symm hy1, ↓reduceIte, add_zero]; exact hRne y hy1
        · rw [hdegR_ins _ _ _ hnot_ac_Padd, hdegR_ins _ _ _ hnot_ac1_Pdel]
          dsimp only; simp only [↓reduceIte, Ne.symm hc_ne_c1, add_zero]
          rw [hPadd_degR_c, hPdel_degR_c]
        · intro e he; rcases mem_insert.1 he with rfl | he'
          · exact ⟨ha1, hc2⟩
          · exact ⟨hRA_mono n (hPadd_lay e he').1, hRC_mono (n + 1) (hPadd_lay e he').2⟩
        · intro e he; rcases mem_insert.1 he with rfl | he'
          · exact ⟨ha1, hc₁1⟩
          · exact ⟨hRA_mono n (hPdel_lay e he').1, hRC_mono n (hPdel_lay e he').2⟩
    -- Dus elke c ∈ RC n heeft degR H c = 2!
    have hRC_full : ∀ n, ∀ c ∈ RC n, BKW.degR H c = 2 := by
      intro n
      induction n with
      | zero => intro c hc; exact absurd hc (notMem_empty c)
      | succ n ih =>
        intro c hc
        by_cases hcn : c ∈ RC n
        · exact ih c hcn
        · by_contra hne2
          have hclt : BKW.degR H c ≤ 1 := by have := hHR2 c; omega
          obtain ⟨Padd, Pdel, hPadd_sub, hPdel_sub, hPcard, hLne, hLa0, hRne, hRc, _, _⟩ :=
            hpath_aug n c hc hcn
          let H' : Finset (P × Fin 6) := (H \ Pdel) ∪ Padd
          have hdisj_HA : Disjoint (H \ Pdel) Padd := by
            rw [disjoint_left]; intro e h1 h2
            exact (mem_sdiff.1 (hPadd_sub h2)).2 (mem_sdiff.1 h1).1
          have hdegL_H' : ∀ x : P, BKW.degL H' x + BKW.degL Pdel x = BKW.degL H x + BKW.degL Padd x := by
            intro x; unfold BKW.degL
            have h1 : (H'.filter (fun e => e.1 = x)).card =
                ((H \ Pdel).filter (fun e => e.1 = x)).card + (Padd.filter (fun e => e.1 = x)).card := by
              rw [← card_union_of_disjoint (disjoint_filter_filter hdisj_HA), ← filter_union]
            have h2 : (H.filter (fun e => e.1 = x)).card =
                ((H \ Pdel).filter (fun e => e.1 = x)).card + (Pdel.filter (fun e => e.1 = x)).card := by
              rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_left),
                  ← filter_union, sdiff_union_of_subset hPdel_sub]
            omega
          have hdegR_H' : ∀ y : Fin 6, BKW.degR H' y + BKW.degR Pdel y = BKW.degR H y + BKW.degR Padd y := by
            intro y; unfold BKW.degR
            have h1 : (H'.filter (fun e => e.2 = y)).card =
                ((H \ Pdel).filter (fun e => e.2 = y)).card + (Padd.filter (fun e => e.2 = y)).card := by
              rw [← card_union_of_disjoint (disjoint_filter_filter hdisj_HA), ← filter_union]
            have h2 : (H.filter (fun e => e.2 = y)).card =
                ((H \ Pdel).filter (fun e => e.2 = y)).card + (Pdel.filter (fun e => e.2 = y)).card := by
              rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_left),
                  ← filter_union, sdiff_union_of_subset hPdel_sub]
            omega
          have hH'V : Valid H' := by
            refine ⟨union_subset (sdiff_subset.trans hHsub) (hPadd_sub.trans sdiff_subset), ?_, ?_⟩
            · intro a haA
              have hd := hdegL_H' a
              by_cases ha0 : a = a₀
              · subst ha0; omega
              · have := hLne a haA ha0; have := hHL2 a haA; omega
            · intro y
              have hd := hdegR_H' y
              by_cases hyc : y = c
              · subst hyc; omega
              · have := hRne y hyc; have := hHR2 y; omega
          have hH'card : H'.card = H.card + 1 := by
            rw [card_union_of_disjoint hdisj_HA, card_sdiff_of_subset hPdel_sub, hPcard]
            have := card_le_card hPdel_sub; omega
          have hle := hHmax H' (mem_filter.2 ⟨mem_powerset.2 hH'V.1, hH'V⟩)
          omega
    -- Vind vast punt n ≤ 12 met RA n = RA (n + 1) en RC n = RC (n + 1)!
    have hfp : ∃ n, RA (n + 1) = RA n ∧ RC (n + 1) = RC n := by
      by_contra hno; push Not at hno
      have hinc : ∀ n, (RA n).card + (RC n).card + 1 ≤ (RA (n + 1)).card + (RC (n + 1)).card := by
        intro n
        have h1 := card_le_card (hRA_mono n)
        have h2 := card_le_card (hRC_mono n)
        by_cases heq1 : RA (n + 1) = RA n
        · have hne2 : RC (n + 1) ≠ RC n := hno n heq1
          have hlt2 : (RC n).card < (RC (n + 1)).card :=
            card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hRC_mono n, hne2.symm⟩)
          omega
        · have hlt1 : (RA n).card < (RA (n + 1)).card :=
            card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hRA_mono n, Ne.symm heq1⟩)
          omega
      have hgrow : ∀ n, n ≤ (RA n).card + (RC n).card := by
        intro n; induction n with
        | zero => omega
        | succ n ih => have := hinc n; omega
      have h12 := hgrow 12
      have hA12 : (RA 12).card ≤ 5 := (card_le_card (hRA_sub 12)).trans hA5
      have hC12 : (RC 12).card ≤ 6 := (card_le_univ _).trans (by simp)
      omega
    obtain ⟨n, hRAn, hRCn⟩ := hfp
    set R_A := RA n
    set R_C := RC n
    have ha₀_in : a₀ ∈ R_A := hRA_mono_le (Nat.zero_le n) (mem_singleton_self a₀)
    have hR_A_sub : R_A ⊆ A := hRA_sub n
    have hk_pos : 1 ≤ R_A.card := card_pos.2 ⟨a₀, ha₀_in⟩
    have hk_le5 : R_A.card ≤ 5 := (card_le_card hR_A_sub).trans hA5
    have hr_le6 : R_C.card ≤ 6 := (card_le_univ _).trans (by simp)
    -- Sluitingseigenschappen bij vast punt:
    have hclosed_C : ∀ e ∈ H, e.2 ∈ R_C → e.1 ∈ R_A := by
      intro e heH heC
      have heA : e.1 ∈ A := (mem_product.1 (mem_filter.1 (hHsub heH)).1).1
      rw [← hRAn, hRA_step]
      exact mem_union_right _ (mem_filter.2 ⟨heA, e.2, hRC_mono n heC, heH⟩)
    have hclosed_A : ∀ a ∈ R_A, ∀ c ∉ R_C, (a, c) ∈ H ∨ c ∈ cols1 a := by
      intro a ha c hc
      by_cases hcol : c ∈ cols1 a
      · exact Or.inr hcol
      · left; by_contra hnotH
        have hG : (a, c) ∈ G \ H :=
          mem_sdiff.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hR_A_sub ha, mem_univ c⟩, hcol⟩, hnotH⟩
        exact hc (hRCn ▸ (by rw [hRC_step]; exact mem_union_right _ (mem_filter.2 ⟨mem_univ c, a, ha, hG⟩)))
    -- Tel H-randen op R_A: 2 * |R_C| + e_out = ∑_{a ∈ R_A} degL H a ≤ 2 * |R_A| - 1!
    let H_in := H.filter (fun e => e.1 ∈ R_A ∧ e.2 ∈ R_C)
    let H_out := H.filter (fun e => e.1 ∈ R_A ∧ e.2 ∉ R_C)
    have hHin_eq : H_in.card = 2 * R_C.card := by
      have hpart : H_in = R_C.biUnion (fun c => H.filter (fun e => e.2 = c)) := by
        ext e; simp only [H_in, mem_filter, mem_biUnion]
        constructor
        · rintro ⟨heH, _, heC⟩; exact ⟨e.2, heC, heH, rfl⟩
        · rintro ⟨c, hcC, heH, rfl⟩; exact ⟨heH, hclosed_C e heH hcC, hcC⟩
      rw [hpart, card_biUnion]
      · calc ∑ c ∈ R_C, BKW.degR H c = ∑ _c ∈ R_C, 2 := sum_congr rfl fun c hc => hRC_full n c hc
          _ = R_C.card * 2 := by simp
          _ = 2 * R_C.card := mul_comm _ _
      · intro c1 _ c2 _ hne; rw [Function.onFun, disjoint_left]
        intro e h1 h2; exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    have hHtot : H_in.card + H_out.card = ∑ a ∈ R_A, BKW.degL H a := by
      rw [← card_union_of_disjoint]
      · have hpart : H_in ∪ H_out = R_A.biUnion (fun a => H.filter (fun e => e.1 = a)) := by
          ext e; simp only [H_in, H_out, mem_union, mem_filter, mem_biUnion]
          constructor
          · rintro (⟨heH, heA, _⟩ | ⟨heH, heA, _⟩) <;> exact ⟨e.1, heA, heH, rfl⟩
          · rintro ⟨a, haA, heH, rfl⟩; by_cases hc : e.2 ∈ R_C
            · exact Or.inl ⟨heH, haA, hc⟩
            · exact Or.inr ⟨heH, haA, hc⟩
        rw [hpart, card_biUnion]
        · rfl
        · intro a1 _ a2 _ hne; rw [Function.onFun, disjoint_left]
          intro e h1 h2; exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      · rw [disjoint_left]; intro e h1 h2; exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2
    have hHsum_le : ∑ a ∈ R_A, BKW.degL H a ≤ 2 * R_A.card - 1 := by
      have hsp := add_sum_erase R_A (fun a => BKW.degL H a) ha₀_in
      have hrest : ∑ a ∈ R_A.erase a₀, BKW.degL H a ≤ 2 * (R_A.card - 1) := by
        calc _ ≤ ∑ _a ∈ R_A.erase a₀, 2 := sum_le_sum fun a ha => hHL2 a (hR_A_sub (mem_of_mem_erase ha))
          _ = (R_A.erase a₀).card * 2 := by simp
          _ = 2 * (R_A.card - 1) := by rw [card_erase_of_mem ha₀_in, mul_comm]
      omega
    -- Tel alle paren in R_A × (univ \ R_C): |R_A| * (6 - |R_C|) ≤ H_out.card + min(3*|R_A|, 3*(6-|R_C|))!
    let ColOut := (R_A ×ˢ (univ \ R_C)).filter (fun e => e.2 ∈ cols1 e.1)
    have hprod_le : R_A.card * (6 - R_C.card) ≤ H_out.card + ColOut.card := by
      have hsub : R_A ×ˢ (univ \ R_C) ⊆ H_out ∪ ColOut := by
        rintro ⟨a, c⟩ hp
        obtain ⟨ha, hc⟩ := mem_product.1 hp
        have hcnot : c ∉ R_C := (mem_sdiff.1 hc).2
        rcases hclosed_A a ha c hcnot with hH | hC
        · exact mem_union_left _ (mem_filter.2 ⟨hH, ha, hcnot⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hp, hC⟩)
      have hcardP : (R_A ×ˢ (univ \ R_C)).card = R_A.card * (6 - R_C.card) := by
        rw [card_product, card_sdiff_of_subset (subset_univ R_C), card_univ, Fintype.card_fin]
      exact hcardP ▸ (card_le_card hsub).trans (card_union_le _ _)
    have hColOut_leA : ColOut.card ≤ 3 * R_A.card := by
      have hpart : ColOut ⊆ R_A.biUnion (fun a => (cols1 a).image (fun c => (a, c))) := by
        rintro ⟨a, c⟩ h
        obtain ⟨hp, hc⟩ := mem_filter.1 h
        exact mem_biUnion.2 ⟨a, (mem_product.1 hp).1, mem_image.2 ⟨c, hc, rfl⟩⟩
      calc ColOut.card ≤ (R_A.biUnion (fun a => (cols1 a).image (fun c => (a, c)))).card := card_le_card hpart
        _ ≤ ∑ a ∈ R_A, ((cols1 a).image (fun c => (a, c))).card := card_biUnion_le
        _ ≤ ∑ a ∈ R_A, (cols1 a).card := sum_le_sum fun a _ => card_image_le
        _ ≤ ∑ _a ∈ R_A, 3 := sum_le_sum fun a ha => hdegA a (hR_A_sub ha)
        _ = 3 * R_A.card := by simp [mul_comm]
    have hColOut_leC : ColOut.card ≤ 3 * (6 - R_C.card) := by
      have hpart : ColOut ⊆ (univ \ R_C).biUnion (fun c => (A.filter (fun a => c ∈ cols1 a)).image (fun a => (a, c))) := by
        rintro ⟨a, c⟩ h
        obtain ⟨hp, hc⟩ := mem_filter.1 h
        exact mem_biUnion.2 ⟨c, (mem_product.1 hp).2,
          mem_image.2 ⟨a, mem_filter.2 ⟨hR_A_sub (mem_product.1 hp).1, hc⟩, rfl⟩⟩
      calc ColOut.card ≤ _ := card_le_card hpart
        _ ≤ ∑ c ∈ univ \ R_C, ((A.filter (fun a => c ∈ cols1 a)).image (fun a => (a, c))).card := card_biUnion_le
        _ ≤ ∑ c ∈ univ \ R_C, (A.filter (fun a => c ∈ cols1 a)).card := sum_le_sum fun c _ => card_image_le
        _ ≤ ∑ _c ∈ univ \ R_C, 3 := sum_le_sum fun c _ => hdegC c
        _ = 3 * (6 - R_C.card) := by
          rw [sum_const, card_sdiff_of_subset (subset_univ R_C), card_univ, Fintype.card_fin]
          simp [mul_comm]
    -- Nu k ∈ {1,2,3,4,5}: k*(6-r) ≤ 2k-2r-1 + min(3k, 3*(6-r)) is altijd onmogelijk!
    rcases (show R_A.card = 1 ∨ R_A.card = 2 ∨ R_A.card = 3 ∨ R_A.card = 4 ∨ R_A.card = 5 by omega) with
        hk | hk | hk | hk | hk <;>
      rw [hk] at hprod_le hColOut_leA hHsum_le <;> omega
  -- Stap 2: 2-randkleuring van H met BKW.list_edge_colouring in Fin 2!
  have hlists : ∀ e ∈ H, max (BKW.degL H e.1) (BKW.degR H e.2) ≤ (univ : Finset (Fin 2)).card := by
    intro e he
    have heA : e.1 ∈ A := (mem_product.1 (mem_filter.1 (hHsub he)).1).1
    have h1 := hHL2 e.1 heA; have h2 := hHR2 e.2
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨χ, -, hχp⟩ := BKW.list_edge_colouring H (fun _ => (univ : Finset (Fin 2))) hlists
  -- Voor elke a ∈ A heeft H precies 1 rand van kleur 0 en 1 rand van kleur 1!
  have hex_col : ∀ a ∈ A, ∀ b : Fin 2, ∃ c : Fin 6, (a, c) ∈ H ∧ χ (a, c) = b := by
    intro a ha b
    obtain ⟨e1, he1, e2, he2, hne⟩ := one_lt_card.1 (show 1 < (H.filter (fun e => e.1 = a)).card by
      have := hHL_eq2 a ha; unfold BKW.degL at this; omega)
    have h1H := (mem_filter.1 he1).1; have h1a := (mem_filter.1 he1).2
    have h2H := (mem_filter.1 he2).1; have h2a := (mem_filter.1 he2).2
    have hχne : χ e1 ≠ χ e2 := hχp e1 h1H e2 h2H hne (Or.inl (h1a.trans h2a.symm))
    have hpair : χ e1 = b ∨ χ e2 = b := by
      have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
      rcases h01 (χ e1) with h1 | h1 <;> rcases h01 (χ e2) with h2 | h2 <;>
        fin_cases b <;> simp_all
    rcases hpair with h | h
    · exact ⟨e1.2, by rw [← h1a]; exact h1H, by rw [← h1a]; exact h⟩
    · exact ⟨e2.2, by rw [← h2a]; exact h2H, by rw [← h2a]; exact h⟩
  let f0 (a : P) : Fin 6 := if h : a ∈ A then Classical.choose (hex_col a h 0) else 0
  let f1 (a : P) : Fin 6 := if h : a ∈ A then Classical.choose (hex_col a h 1) else 0
  have hf0_spec : ∀ a (ha : a ∈ A), (a, f0 a) ∈ H ∧ χ (a, f0 a) = 0 := fun a ha => by
    simp only [f0, dite_eq_left ha]; exact Classical.choose_spec (hex_col a ha 0)
  have hf1_spec : ∀ a (ha : a ∈ A), (a, f1 a) ∈ H ∧ χ (a, f1 a) = 1 := fun a ha => by
    simp only [f1, dite_eq_left ha]; exact Classical.choose_spec (hex_col a ha 1)
  refine ⟨f0, f1, ?_, ?_, ?_⟩
  · intro a ha
    have h0 := hf0_spec a ha; have h1 := hf1_spec a ha
    refine ⟨(mem_filter.1 (hHsub h0.1)).2, (mem_filter.1 (hHsub h1.1)).2, ?_⟩
    intro hEq
    have := h0.2.symm.trans ((congrArg (fun c => χ (a, c)) hEq).trans h1.2)
    simp at this
  · intro a ha b hb hne hEq
    have h0a := hf0_spec a ha; have h0b := hf0_spec b hb
    exact hχp (a, f0 a) h0a.1 (b, f0 b) h0b.1 (fun h => hne (Prod.mk.inj h).1) (Or.inr hEq)
      (h0a.2.trans h0b.2.symm)
  · intro a ha b hb hne hEq
    have h1a := hf1_spec a ha; have h1b := hf1_spec b hb
    exact hχp (a, f1 a) h1a.1 (b, f1 b) h1b.1 (fun h => hne (Prod.mk.inj h).1) (Or.inr hEq)
      (h1a.2.trans h1b.2.symm)

/-! ## 3. Onvoorwaardelijke 2-ster-Hall-stelling (`hz_2star_hall`) -/

/-- De 2-ster `H_Z = {M ∈ Hp F L \ {L} : z₁ ∈ M ∨ z₂ ∈ M}` met buitenmatching `M₀ ⊆ H_Z ∩ Out`
is onder `∀ M ∈ F, M.card ≤ 5`, `countL F 4 ≤ 4` en `(countL F 5 = 1 ∨ (countL F 5 = 2 ∧ countL F 4 = 0))`
altijd geldig 6-kleurbaar in `Fin 6`, zodra `|(S₁ \ {L₁₂}) \ M₀| ≤ C` en `|(S₂ \ {L₁₂}) \ M₀| ≤ C`
(met `C = 6` als `L₁₂ ∈ M₀`, anders `C = 5`). -/
theorem hz_2star_hall {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hmax : ∀ M ∈ F, M.card ≤ 5)
    (hfq : (countL F 5 = 1 ∧ countL F 4 ≤ 4) ∨ (countL F 5 = 2 ∧ countL F 4 = 0))
    {z₁ z₂ : P} (hz₁ : z₁ ∉ L) (hz₂ : z₂ ∉ L) (hzne : z₁ ≠ z₂)
    (M₀ : Finset Line)
    (hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M)))
    (hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C) :
    ∃ cHZ : Line → Fin 6,
      let HZ := (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M))
      ∀ M ∈ HZ \ M₀, ∀ N ∈ HZ \ M₀, M ≠ N → ¬ Disjoint M N → cHZ M ≠ cHZ N := by
  classical
  obtain ⟨L₁₂, hL₁₂F, hz₁L12, hz₂L12⟩ := g.complete z₁ z₂ hzne
  have hL₁₂_neL : L₁₂ ≠ L := fun h => hz₁ (h ▸ hz₁L12)
  have hL₁₂_Hp : L₁₂ ∈ Hp F L := by
    refine mem_filter.2 ⟨hL₁₂F, Or.inr ?_⟩
    have hsub : ({z₁, z₂} : Finset P) ⊆ L₁₂ \ L := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact mem_sdiff.2 ⟨hz₁L12, hz₁⟩
      · rw [mem_singleton.1 hx]; exact mem_sdiff.2 ⟨hz₂L12, hz₂⟩
    rw [← card_pair hzne]; exact card_le_card hsub
  set HZ := (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M))
  set S₁ := (thru (Hp F L) z₁).erase L₁₂ \ M₀
  set S₂ := (thru (Hp F L) z₂).erase L₁₂ \ M₀
  set C : ℕ := if L₁₂ ∈ M₀ then 6 else 5
  have ⟨hS₁C, hS₂C⟩ := hM₀_cap L₁₂ hL₁₂F hz₁L12 hz₂L12
  have hC_ge5 : 5 ≤ C := by dsimp only [C]; split_ifs <;> omega
  have hC_le6 : C ≤ 6 := by dsimp only [C]; split_ifs <;> omega
  have hS₁_sub : ∀ M ∈ S₁, M ∈ F ∧ z₁ ∈ M ∧ z₂ ∉ M ∧ M ≠ L := by
    intro M hM
    have h1 := mem_erase.1 (mem_sdiff.1 hM).1
    have h2 := mem_thru.1 h1.2
    have hMF := (mem_filter.1 h2.1).1
    refine ⟨hMF, h2.2, ?_, fun h => hz₁ (h ▸ h2.2)⟩
    intro hz2M
    exact h1.1 (g.eq hMF hL₁₂F hzne h2.2 hz2M hz₁L12 hz₂L12)
  have hS₂_sub : ∀ M ∈ S₂, M ∈ F ∧ z₂ ∈ M ∧ z₁ ∉ M ∧ M ≠ L := by
    intro M hM
    have h1 := mem_erase.1 (mem_sdiff.1 hM).1
    have h2 := mem_thru.1 h1.2
    have hMF := (mem_filter.1 h2.1).1
    refine ⟨hMF, h2.2, ?_, fun h => hz₂ (h ▸ h2.2)⟩
    intro hz1M
    exact h1.1 (g.eq hMF hL₁₂F hzne hz1M h2.2 hz₁L12 hz₂L12)
  have hS12_disj : Disjoint S₁ S₂ := by
    rw [disjoint_left]; intro M h1 h2; exact (hS₁_sub M h1).2.2.1 (hS₂_sub M h2).2.1
  -- Ken distincte kleuren in Fin C toe aan S₁!
  let eS₁ : S₁ ≃ Fin S₁.card := S₁.equivFin
  let colS₁ (M : Line) : Fin C :=
    if h : M ∈ S₁ then ⟨(eS₁ ⟨M, h⟩).val, lt_of_lt_of_le (eS₁ ⟨M, h⟩).isLt hS₁C⟩
    else ⟨0, by omega⟩
  have hcolS₁_inj : ∀ M ∈ S₁, ∀ N ∈ S₁, colS₁ M = colS₁ N → M = N := by
    intro M hM N hN hEq
    simp only [colS₁, dite_eq_left hM, dite_eq_left hN, Fin.mk.injEq] at hEq
    exact congrArg Subtype.val (eS₁.injective (Fin.ext hEq))
  -- Beschikbare kleuren in Fin C voor elke M ∈ S₂: vermijd kleuren van snijdende lijnen N ∈ S₁!
  let avail (M : Line) : Finset (Fin C) :=
    univ \ (S₁.filter (fun N => ¬ Disjoint M N)).image colS₁
  -- Hall-voorwaarde voor avail op S₂!
  have hHall : ∀ T ⊆ S₂, T.card ≤ (T.biUnion avail).card := by
    intro T hTsub
    by_cases hT0 : T = ∅
    · subst hT0; simp
    -- Zij B = lijnen in S₁ die ELKE lijn M ∈ T snijden!
    let B : Finset Line := S₁.filter (fun N => ∀ M ∈ T, ¬ Disjoint M N)
    have hNsub : univ \ B.image colS₁ ⊆ T.biUnion avail := by
      intro c hc
      have hcnot : c ∉ B.image colS₁ := (mem_sdiff.1 hc).2
      by_cases hexN : ∃ N ∈ S₁, colS₁ N = c
      · obtain ⟨N, hNS₁, rfl⟩ := hexN
        have hNnotB : N ∉ B := fun h => hcnot (mem_image.2 ⟨N, h, rfl⟩)
        have hexM : ∃ M ∈ T, Disjoint M N := by
          by_contra hall; push Not at hall
          exact hNnotB (mem_filter.2 ⟨hNS₁, hall⟩)
        obtain ⟨M, hMT, hdis⟩ := hexM
        refine mem_biUnion.2 ⟨M, hMT, mem_sdiff.2 ⟨mem_univ _, ?_⟩⟩
        intro himg
        obtain ⟨N', hN'f, hN'c⟩ := mem_image.1 himg
        have hNN' := hcolS₁_inj N' (mem_filter.1 hN'f).1 N hNS₁ hN'c
        exact (mem_filter.1 hN'f).2 (hNN' ▸ hdis)
      · obtain ⟨M, hMT⟩ := nonempty_iff_ne_empty.2 hT0
        refine mem_biUnion.2 ⟨M, hMT, mem_sdiff.2 ⟨mem_univ _, ?_⟩⟩
        intro himg
        obtain ⟨N', hN'f, hN'c⟩ := mem_image.1 himg
        exact hexN ⟨N', (mem_filter.1 hN'f).1, hN'c⟩
    have hcard_ge : C - B.card ≤ (T.biUnion avail).card := by
      have h1 := card_le_card hNsub
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
      have h2 : (B.image colS₁).card ≤ B.card := card_image_le
      omega
    -- Kern-lemma 1: voor elke M ∈ T geldt B.card ≤ M.card - 1 (want de lijnen in B zijn disjunct buiten z₁, en snijden M \ {z₂}!).
    have hB_le_M : ∀ M ∈ T, B.card ≤ M.card - 1 := by
      intro M hMT
      have hMS₂ := hTsub hMT
      have hpd : (B : Set Line).PairwiseDisjoint (fun N => N ∩ (M.erase z₂)) := by
        intro N1 h1 N2 h2 hne
        rw [Function.onFun, disjoint_left]; intro x hx1 hx2
        have hxz1 : x ≠ z₁ := fun h => (hS₂_sub M hMS₂).2.2.1 (h ▸ mem_of_mem_erase (mem_inter.1 hx1).2)
        exact hne (g.eq (hS₁_sub N1 (mem_filter.1 h1).1).1 (hS₁_sub N2 (mem_filter.1 h2).1).1 hxz1
          (mem_inter.1 hx1).1 (hS₁_sub N1 (mem_filter.1 h1).1).2.1
          (mem_inter.1 hx2).1 (hS₁_sub N2 (mem_filter.1 h2).1).2.1)
      have hsub : B.biUnion (fun N => N ∩ (M.erase z₂)) ⊆ M.erase z₂ := by
        intro x hx; obtain ⟨N, -, hxN⟩ := mem_biUnion.1 hx; exact (mem_inter.1 hxN).2
      have hle := card_le_card hsub
      rw [card_biUnion hpd, card_erase_of_mem (hS₂_sub M hMS₂).2.1] at hle
      have hge : B.card ≤ ∑ N ∈ B, (N ∩ M.erase z₂).card := by
        calc B.card = ∑ _N ∈ B, 1 := by simp
          _ ≤ ∑ N ∈ B, (N ∩ M.erase z₂).card := sum_le_sum fun N hN => by
            obtain ⟨x, hxM, hxN⟩ := not_disjoint_iff.1 ((mem_filter.1 hN).2 M hMT)
            have hxz2 : x ≠ z₂ := fun h => (hS₁_sub N (mem_filter.1 hN).1).2.2.1 (h ▸ hxN)
            exact card_pos.2 ⟨x, mem_inter.2 ⟨hxN, mem_erase.2 ⟨hxz2, hxM⟩⟩⟩
      omega
    -- Kern-lemma 2: voor elke N ∈ B geldt T.card ≤ N.card - 1 (symmetrisch!).
    have hT_le_N : ∀ N ∈ B, T.card ≤ N.card - 1 := by
      intro N hNB
      have hNS₁ := (mem_filter.1 hNB).1
      have hpd : (T : Set Line).PairwiseDisjoint (fun M => M ∩ (N.erase z₁)) := by
        intro M1 h1 M2 h2 hne
        rw [Function.onFun, disjoint_left]; intro x hx1 hx2
        have hxz2 : x ≠ z₂ := fun h => (hS₁_sub N hNS₁).2.2.1 (h ▸ mem_of_mem_erase (mem_inter.1 hx1).2)
        exact hne (g.eq (hS₂_sub M1 (hTsub h1)).1 (hS₂_sub M2 (hTsub h2)).1 hxz2
          (mem_inter.1 hx1).1 (hS₂_sub M1 (hTsub h1)).2.1
          (mem_inter.1 hx2).1 (hS₂_sub M2 (hTsub h2)).2.1)
      have hsub : T.biUnion (fun M => M ∩ (N.erase z₁)) ⊆ N.erase z₁ := by
        intro x hx; obtain ⟨M, -, hxM⟩ := mem_biUnion.1 hx; exact (mem_inter.1 hxM).2
      have hle := card_le_card hsub
      rw [card_biUnion hpd, card_erase_of_mem (hS₁_sub N hNS₁).2.1] at hle
      have hge : T.card ≤ ∑ M ∈ T, (M ∩ N.erase z₁).card := by
        calc T.card = ∑ _M ∈ T, 1 := by simp
          _ ≤ ∑ M ∈ T, (M ∩ N.erase z₁).card := sum_le_sum fun M hM => by
            obtain ⟨x, hxM, hxN⟩ := not_disjoint_iff.1 ((mem_filter.1 hNB).2 M hM)
            have hxz1 : x ≠ z₁ := fun h => (hS₂_sub M (hTsub hM)).2.2.1 (h ▸ hxM)
            exact card_pos.2 ⟨x, mem_inter.2 ⟨hxM, mem_erase.2 ⟨hxz1, hxN⟩⟩⟩
      omega
    -- Nu de 5 korte gevallen voor T.card ∈ {1, 2, 3, 4, ≥ 5}!
    have hT_le6 : T.card ≤ C := (card_le_card hTsub).trans hS₂C
    have hcount5_other : (F.filter (fun M => M ≠ L ∧ M.card = 5)).card ≤ 1 := by
      have hsub : insert L (F.filter (fun M => M ≠ L ∧ M.card = 5)) ⊆ F.filter (fun M => M.card = 5) := by
        intro M hM; rcases mem_insert.1 hM with rfl | hM'
        · exact mem_filter.2 ⟨hL, h5⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hM').1, (mem_filter.1 hM').2.2⟩
      have hnotL : L ∉ F.filter (fun M => M ≠ L ∧ M.card = 5) := fun h => (mem_filter.1 h).2.1 rfl
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnotL] at hle
      unfold countL at hfq
      rcases hfq with ⟨hf1, _⟩ | ⟨hf2, _⟩ <;> omega
    have hcount45_other : (F.filter (fun M => M ≠ L ∧ 4 ≤ M.card)).card ≤ 4 := by
      have hsub : F.filter (fun M => M ≠ L ∧ 4 ≤ M.card) ⊆
          F.filter (fun M => M.card = 4) ∪ F.filter (fun M => M ≠ L ∧ M.card = 5) := by
        intro M hM; obtain ⟨hMF, hneL, h4⟩ := mem_filter.1 hM
        have h5' := hmax M hMF
        by_cases h4eq : M.card = 4
        · exact mem_union_left _ (mem_filter.2 ⟨hMF, h4eq⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hMF, hneL, by omega⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      unfold countL at hfq
      rcases hfq with ⟨hf1, hq4⟩ | ⟨hf2, hq0⟩
      · have h5zero : (F.filter (fun M => M ≠ L ∧ M.card = 5)).card = 0 := by
          have hs : insert L (F.filter (fun M => M ≠ L ∧ M.card = 5)) ⊆ F.filter (fun M => M.card = 5) := by
            intro M hM; rcases mem_insert.1 hM with rfl | hM'
            · exact mem_filter.2 ⟨hL, h5⟩
            · exact mem_filter.2 ⟨(mem_filter.1 hM').1, (mem_filter.1 hM').2.2⟩
          have hnotL : L ∉ F.filter (fun M => M ≠ L ∧ M.card = 5) := fun h => (mem_filter.1 h).2.1 rfl
          have := card_le_card hs; rw [card_insert_of_notMem hnotL] at this; omega
        omega
      · omega
    have hTpos : 1 ≤ T.card := card_pos.2 (nonempty_iff_ne_empty.2 hT0)
    by_cases hT1 : T.card = 1
    · obtain ⟨M, hMT⟩ := card_pos.1 (show 0 < T.card by omega)
      have h1 := hB_le_M M hMT; have h2 := hmax M (hS₂_sub M (hTsub hMT)).1
      omega
    by_cases hT2 : T.card = 2
    · -- B.card ≤ 3, want B.card = 4 forceert beide lijnen van T tot grootte 5 (tegenspraak met f ≤ 2)!
      have hB3 : B.card ≤ 3 := by
        by_contra hB4
        have hT5 : T ⊆ F.filter (fun M => M ≠ L ∧ M.card = 5) := by
          intro M hMT
          have h1 := hB_le_M M hMT; have h2 := hmax M (hS₂_sub M (hTsub hMT)).1
          exact mem_filter.2 ⟨(hS₂_sub M (hTsub hMT)).1, (hS₂_sub M (hTsub hMT)).2.2.2, by omega⟩
        have := card_le_card hT5; omega
      omega
    by_cases hT3 : T.card = 3
    · -- B.card ≤ 2, want B.card ≥ 3 forceert B ∪ T (≥ 6 lijnen) tot grootte ≥ 4 (tegenspraak met ≤ 4)!
      have hB2 : B.card ≤ 2 := by
        by_contra hB3
        have hBT_disj : Disjoint B T := hS12_disj.mono (filter_subset _ S₁) hTsub
        have hBT4 : B ∪ T ⊆ F.filter (fun M => M ≠ L ∧ 4 ≤ M.card) := by
          intro M hM; rcases mem_union.1 hM with hMB | hMT
          · have h1 := hT_le_N M hMB
            exact mem_filter.2 ⟨(hS₁_sub M (mem_filter.1 hMB).1).1,
              (hS₁_sub M (mem_filter.1 hMB).1).2.2.2, by omega⟩
          · have h1 := hB_le_M M hMT
            exact mem_filter.2 ⟨(hS₂_sub M (hTsub hMT)).1,
              (hS₂_sub M (hTsub hMT)).2.2.2, by omega⟩
        have := card_le_card hBT4
        rw [card_union_of_disjoint hBT_disj] at this
        omega
      omega
    by_cases hT4 : T.card = 4
    · -- B.card ≤ 1, want elke N ∈ B heeft grootte 5!
      have hB1 : B.card ≤ 1 := by
        have hB5 : B ⊆ F.filter (fun M => M ≠ L ∧ M.card = 5) := by
          intro N hNB
          have h1 := hT_le_N N hNB; have h2 := hmax N (hS₁_sub N (mem_filter.1 hNB).1).1
          exact mem_filter.2 ⟨(hS₁_sub N (mem_filter.1 hNB).1).1,
            (hS₁_sub N (mem_filter.1 hNB).1).2.2.2, by omega⟩
        exact (card_le_card hB5).trans hcount5_other
      omega
    · -- T.card ≥ 5: B = ∅, want elke N ∈ B zou grootte ≥ 6 hebben!
      have hB0 : B = ∅ := by
        ext N; simp only [notMem_empty, iff_false]
        intro hNB
        have h1 := hT_le_N N hNB; have h2 := hmax N (hS₁_sub N (mem_filter.1 hNB).1).1
        omega
      rw [hB0, card_empty] at hcard_ge
      omega
  -- Pas Hall toe op S₂ → Fin C!
  have hHallSub : ∀ s : Finset S₂, s.card ≤ (s.biUnion (fun M => avail M.val)).card := by
    intro s
    have himg_sub : s.image Subtype.val ⊆ S₂ := fun M hM => by
      obtain ⟨M', _, rfl⟩ := mem_image.1 hM; exact M'.property
    have himg_card : (s.image Subtype.val).card = s.card :=
      card_image_of_injOn (fun x _ y _ h => Subtype.ext h)
    have hbiu : (s.image Subtype.val).biUnion avail = s.biUnion (fun M => avail M.val) := by
      ext c; simp [mem_biUnion, mem_image]
    rw [← himg_card, ← hbiu]
    exact hHall (s.image Subtype.val) himg_sub
  obtain ⟨φ₂, hφ₂_inj, hφ₂_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun M : S₂ => avail M.val)).1 hHallSub
  -- Definieer cHZ op HZ \ M₀: S₁ via colS₁, S₂ via φ₂, en L₁₂ (indien ∉ M₀) krijgt kleur 5!
  let liftC (c : Fin C) : Fin 6 := ⟨c.val, lt_of_lt_of_le c.isLt hC_le6⟩
  let cHZ : Line → Fin 6 := fun M =>
    if M ∈ S₁ then liftC (colS₁ M)
    else if h2 : M ∈ S₂ then liftC (φ₂ ⟨M, h2⟩)
    else 5
  have hHZ_part : ∀ M ∈ HZ \ M₀, M ∈ S₁ ∨ M ∈ S₂ ∨ (M = L₁₂ ∧ L₁₂ ∉ M₀) := by
    intro M hM
    obtain ⟨hMHZ, hMnotM₀⟩ := mem_sdiff.1 hM
    obtain ⟨hMHp, _, hz12⟩ := mem_filter.1 hMHZ
    by_cases hEq : M = L₁₂
    · exact Or.inr (Or.inr ⟨hEq, hEq ▸ hMnotM₀⟩)
    · rcases hz12 with hz1M | hz2M
      · exact Or.inl (mem_sdiff.2 ⟨mem_erase.2 ⟨hEq, mem_thru.2 ⟨hMHp, hz1M⟩⟩, hMnotM₀⟩)
      · exact Or.inr (Or.inl (mem_sdiff.2 ⟨mem_erase.2 ⟨hEq, mem_thru.2 ⟨hMHp, hz2M⟩⟩, hMnotM₀⟩))
  have hlift_ne5 : L₁₂ ∉ M₀ → ∀ c : Fin C, liftC c ≠ (5 : Fin 6) := by
    intro hnot c hEq
    have hC5 : C = 5 := by dsimp only [C]; simp [hnot]
    have hlt := c.isLt
    have hval := congrArg Fin.val hEq
    dsimp only [liftC] at hval; simp at hval; omega
  have hlift_inj : Function.Injective liftC := fun a b h =>
    Fin.ext (show a.val = b.val from congrArg (Fin.val (n := 6)) h)
  refine ⟨cHZ, ?_⟩
  dsimp only
  intro M hM N hN hne hnd hEq
  rcases hHZ_part M hM with hM1 | hM2 | ⟨hM12, hnotM₀⟩ <;>
    rcases hHZ_part N hN with hN1 | hN2 | ⟨hN12, hnotM₀'⟩
  · simp only [cHZ, hM1, hN1, ↓reduceIte] at hEq
    exact hne (hcolS₁_inj M hM1 N hN1 (hlift_inj hEq))
  · have hNnot1 : N ∉ S₁ := disjoint_right.1 hS12_disj hN2
    simp only [cHZ, hM1, hNnot1, ↓reduceIte, dite_eq_left hN2] at hEq
    have hCeq : colS₁ M = φ₂ ⟨N, hN2⟩ := hlift_inj hEq
    have hmem := hφ₂_mem ⟨N, hN2⟩
    rw [← hCeq] at hmem
    exact (mem_sdiff.1 hmem).2 (mem_image.2 ⟨M, mem_filter.2 ⟨hM1, fun hd => hnd hd.symm⟩, rfl⟩)
  · rw [hN12] at hEq
    have hLnot1 : L₁₂ ∉ S₁ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    have hLnot2 : L₁₂ ∉ S₂ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    simp only [cHZ, hM1, hLnot1, ↓reduceIte, dite_eq_right hLnot2] at hEq
    exact hlift_ne5 hnotM₀' (colS₁ M) hEq
  · have hMnot1 : M ∉ S₁ := disjoint_right.1 hS12_disj hM2
    simp only [cHZ, hMnot1, hN1, ↓reduceIte, dite_eq_left hM2] at hEq
    have hCeq : φ₂ ⟨M, hM2⟩ = colS₁ N := hlift_inj hEq
    have hmem := hφ₂_mem ⟨M, hM2⟩
    rw [hCeq] at hmem
    exact (mem_sdiff.1 hmem).2 (mem_image.2 ⟨N, mem_filter.2 ⟨hN1, hnd⟩, rfl⟩)
  · have hMnot1 : M ∉ S₁ := disjoint_right.1 hS12_disj hM2
    have hNnot1 : N ∉ S₁ := disjoint_right.1 hS12_disj hN2
    simp only [cHZ, hMnot1, hNnot1, ↓reduceIte, dite_eq_left hM2, dite_eq_left hN2] at hEq
    exact hne (congrArg Subtype.val (hφ₂_inj (hlift_inj hEq)))
  · rw [hN12] at hEq
    have hMnot1 : M ∉ S₁ := disjoint_right.1 hS12_disj hM2
    have hLnot1 : L₁₂ ∉ S₁ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    have hLnot2 : L₁₂ ∉ S₂ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    simp only [cHZ, hMnot1, hLnot1, ↓reduceIte, dite_eq_left hM2, dite_eq_right hLnot2] at hEq
    exact hlift_ne5 hnotM₀' (φ₂ ⟨M, hM2⟩) hEq
  · rw [hM12] at hEq
    have hLnot1 : L₁₂ ∉ S₁ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    have hLnot2 : L₁₂ ∉ S₂ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    simp only [cHZ, hLnot1, hN1, ↓reduceIte, dite_eq_right hLnot2] at hEq
    exact hlift_ne5 hnotM₀ (colS₁ N) hEq.symm
  · rw [hM12] at hEq
    have hNnot1 : N ∉ S₁ := disjoint_right.1 hS12_disj hN2
    have hLnot1 : L₁₂ ∉ S₁ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    have hLnot2 : L₁₂ ∉ S₂ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
    simp only [cHZ, hLnot1, hNnot1, ↓reduceIte, dite_eq_right hLnot2, dite_eq_left hN2] at hEq
    exact hlift_ne5 hnotM₀ (φ₂ ⟨N, hN2⟩) hEq.symm
  · exact absurd (hM12.trans hN12.symm) hne

/-! ## 4. Hoofdreductie `colorable_of_Z_M0_PrExtra` (Lemma 2.2 + `color_PrZ_always` + `hz_2star_hall` + `assemble5`) -/

/-- Kleurverschuiving van `Fin 6` naar `C₁ = {1..6} ⊆ Fin 13`. -/
def shiftC1 (c : Fin 6) : Fin 13 := ⟨c.val + 1, by omega⟩

/-- Kleurverschuiving van `Fin 6` naar `C₂ = {7..12} ⊆ Fin 13`. -/
def shiftC2 (c : Fin 6) : Fin 13 := ⟨c.val + 7, by omega⟩

theorem shiftC1_inj : Function.Injective shiftC1 := fun a b h => by
  have := congrArg Fin.val h; simp [shiftC1] at this; exact Fin.ext (by omega)

theorem shiftC2_inj : Function.Injective shiftC2 := fun a b h => by
  have := congrArg Fin.val h; simp [shiftC2] at this; exact Fin.ext (by omega)

theorem shiftC1_ne_zero (c : Fin 6) : shiftC1 c ≠ 0 := fun h => by
  have := congrArg Fin.val h; simp [shiftC1] at this

theorem shiftC2_ne_zero (c : Fin 6) : shiftC2 c ≠ 0 := fun h => by
  have := congrArg Fin.val h; simp [shiftC2] at this

theorem shiftC1_ne_shiftC2 (a b : Fin 6) : shiftC1 a ≠ shiftC2 b := fun h => by
  have := congrArg Fin.val h; simp [shiftC1, shiftC2] at this; omega

/-- **Hoofdreductie van de monotone `|Z| = 2`-architectuur (`colorable_of_Z_M0_PrExtra`):**
Gegeven `(Z = {z₁, z₂}, cY, M₀, PrEx, cEx)` die aan de lokale `Fin 6`-voorwaarden en de
algebraïsche Lemma 2.2-ongelijkheden `(L)` en `(R)` voldoet, kleuren `color_PrZ_always` en
`hz_2star_hall` automatisch `Pr_Z` en `H_Z \ M₀`, waarna `assemble5` direct `Colorable F` geeft. -/
theorem colorable_of_Z_M0_PrExtra {F : Finset Line} {L : Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hmax : ∀ M ∈ F, M.card ≤ 5)
    (hfq : (countL F 5 = 1 ∧ countL F 4 ≤ 4) ∨ (countL F 5 = 2 ∧ countL F 4 = 0))
    {z₁ z₂ : P} (hz₁ : z₁ ∉ L) (hz₂ : z₂ ∉ L) (hzne : z₁ ≠ z₂)
    (cY : Line → Fin 6)
    (hHY_proper : ∀ M ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      ∀ N ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      M ≠ N → ¬ Disjoint M N → cY M ≠ cY N)
    (M₀ : Finset Line)
    (hM₀_sub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M)))
    (hM₀_out : ∀ M ∈ M₀, M ∈ Out F L)
    (hM₀_disj : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N)
    (hM₀_cap : ∀ L₁₂ ∈ F, z₁ ∈ L₁₂ → z₂ ∈ L₁₂ →
      let C := if L₁₂ ∈ M₀ then 6 else 5
      ((thru (Hp F L) z₁).erase L₁₂ \ M₀).card ≤ C ∧
      ((thru (Hp F L) z₂).erase L₁₂ \ M₀).card ≤ C)
    (PrEx : Finset (P × P)) (cEx : P × P → Fin 6)
    (hPrEx_sub : PrEx ⊆ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂))
    (hPrEx_proper : ∀ e ∈ PrEx, ∀ f ∈ PrEx, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → cEx e ≠ cEx f)
    (hPrEx_mixed : ∀ e ∈ PrEx, ∀ M ∈ (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M),
      (e.1 ∈ M ∨ e.2 ∈ M) → cY M ≠ cEx e)
    -- Voorwaarden voor `color_PrZ_always` op `A_Z = {a ∈ L : (a, z₁) ∈ E ∨ (a, z₂) ∈ E}`:
    (hAZ_degA : ∀ a ∈ L.filter (fun a => (a, z₁) ∈ E F L ∨ (a, z₂) ∈ E F L),
      (((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).image cY ∪
        (PrEx.filter (fun e => e.1 = a)).image cEx).card ≤ 3)
    (hAZ_degC : ∀ c : Fin 6,
      ((L.filter (fun a => (a, z₁) ∈ E F L ∨ (a, z₂) ∈ E F L)).filter (fun a =>
        c ∈ ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).image cY ∪
            (PrEx.filter (fun e => e.1 = a)).image cEx)).card ≤ 3)
    -- Algebraïsche Lemma 2.2-voorwaarden voor elk overblijvend kruispaar `(a, y) ∈ E_Y \ PrEx`:
    (hLR : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂) \ PrEx,
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := (PrEx.filter (fun f => f.1 = a)).card
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := (PrEx.filter (fun f => f.2 = y)).card
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      let ov1 := r1 + pZ + exA + dY + qY - 6
      r F L a + (pZ + exA) + o F L y ≤ 7 + (ov0 + ov1) ∧
      d F L y + qY ≤ 4 + r F L a + ex F L a + (ov0 + ov1)) :
    EFL13Completion.Colorable F := by
  classical
  set HY : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)
  set HZ : Finset Line := (Hp F L).filter (fun M => M ≠ L ∧ (z₁ ∈ M ∨ z₂ ∈ M))
  set PrZ : Finset (P × P) := (E F L).filter (fun e => e.2 = z₁ ∨ e.2 = z₂)
  set Pr : Finset (P × P) := PrEx ∪ PrZ
  set AZ : Finset P := L.filter (fun a => (a, z₁) ∈ E F L ∨ (a, z₂) ∈ E F L)
  let cols1 (a : P) : Finset (Fin 6) :=
    ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).image cY ∪
      (PrEx.filter (fun e => e.1 = a)).image cEx
  have hAZ5 : AZ.card ≤ 5 := (card_le_card (filter_subset _ L)).trans (by omega)
  -- Stap 1: kleur PrZ via color_PrZ_always!
  obtain ⟨f0, f1, hf_ok, hf0_inj, hf1_inj⟩ := color_PrZ_always hAZ5 cols1 hAZ_degA hAZ_degC
  -- Stap 2: kleur HZ \ M₀ via hz_2star_hall!
  obtain ⟨cHZ, hcHZ_prop⟩ := hz_2star_hall g hL h5 hmax hfq hz₁ hz₂ hzne M₀ hM₀_sub hM₀_cap
  -- Stap 3: stel (c0, cp) in Fin 13 samen!
  let c0 : Line → Fin 13 := fun M =>
    if M = L ∨ M ∈ M₀ then 0
    else if M ∈ HY then shiftC1 (cY M)
    else shiftC2 (cHZ M)
  let cp : P × P → Fin 13 := fun e =>
    if e ∈ PrEx then shiftC1 (cEx e)
    else if e.2 = z₁ then shiftC1 (f0 e.1)
    else shiftC1 (f1 e.1)
  have hPr_sub : Pr ⊆ E F L := union_subset (hPrEx_sub.trans (filter_subset _ _)) (filter_subset _ _)
  have hPr_disj : Disjoint PrEx PrZ := by
    rw [disjoint_left]; intro e h1 h2
    have := (mem_filter.1 (hPrEx_sub h1)).2
    rcases (mem_filter.1 h2).2 with h | h
    · exact this.1 h
    · exact this.2 h
  have hHY_HZ_disj : Disjoint HY HZ := by
    rw [disjoint_left]; intro M h1 h2
    have h1' := (mem_filter.1 h1).2.2
    rcases (mem_filter.1 h2).2.2 with h | h
    · exact h1'.1 h
    · exact h1'.2 h
  have hHp_part : ∀ M ∈ Hp F L, M = L ∨ M ∈ M₀ ∨ M ∈ HY ∨ M ∈ HZ \ M₀ := by
    intro M hM
    by_cases hML : M = L
    · exact Or.inl hML
    by_cases hMM0 : M ∈ M₀
    · exact Or.inr (Or.inl hMM0)
    by_cases hz : z₁ ∈ M ∨ z₂ ∈ M
    · exact Or.inr (Or.inr (Or.inr (mem_sdiff.2 ⟨mem_filter.2 ⟨hM, hML, hz⟩, hMM0⟩)))
    · push Not at hz
      exact Or.inr (Or.inr (Or.inl (mem_filter.2 ⟨hM, hML, hz⟩)))
  have hL_not_M0 : L ∉ M₀ := fun h => (mem_filter.1 (hM₀_sub h)).2.1 rfl
  have hHY_not_M0 : ∀ M ∈ HY, M ∉ M₀ := fun M hM h0 => disjoint_left.1 hHY_HZ_disj hM (hM₀_sub h0)
  have hM0_disj_L : ∀ M ∈ M₀, Disjoint M L := fun M hM => (mem_filter.1 (hM₀_out M hM)).2
  -- Geldigheid van c0 op Hp F L:
  have hproper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N := by
    intro M hM N hN hne hnd
    rcases hHp_part M hM with rfl | hM0 | hMY | hMZ <;>
      rcases hHp_part N hN with rfl | hN0 | hNY | hNZ
    · exact absurd rfl hne
    · exact absurd (hM0_disj_L N hN0).symm hnd
    · simp only [c0, true_or, ↓reduceIte, (mem_filter.1 hNY).2.1, hHY_not_M0 N hNY, or_self, hNY]
      exact (shiftC1_ne_zero _).symm
    · have hNL := (mem_filter.1 (mem_sdiff.1 hNZ).1).2.1
      have hNM0 := (mem_sdiff.1 hNZ).2
      have hNnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hNZ).1
      simp only [c0, true_or, ↓reduceIte, hNL, hNM0, or_self, hNnotY]
      exact (shiftC2_ne_zero _).symm
    · exact absurd (hM0_disj_L M hM0) hnd
    · exact absurd (hM₀_disj M hM0 N hN0 hne) hnd
    · simp only [c0, hM0, or_true, ↓reduceIte, (mem_filter.1 hNY).2.1, hHY_not_M0 N hNY, or_self, hNY]
      exact (shiftC1_ne_zero _).symm
    · have hNL := (mem_filter.1 (mem_sdiff.1 hNZ).1).2.1
      have hNM0 := (mem_sdiff.1 hNZ).2
      have hNnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hNZ).1
      simp only [c0, hM0, or_true, ↓reduceIte, hNL, hNM0, or_self, hNnotY]
      exact (shiftC2_ne_zero _).symm
    · simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, or_self, ↓reduceIte, hMY, true_or]
      exact shiftC1_ne_zero _
    · simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, or_self, ↓reduceIte, hMY, hN0, or_true]
      exact shiftC1_ne_zero _
    · simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, (mem_filter.1 hNY).2.1,
        hHY_not_M0 N hNY, or_self, ↓reduceIte, hMY, hNY]
      exact fun h => hHY_proper M hMY N hNY hne hnd (shiftC1_inj h)
    · have hNL := (mem_filter.1 (mem_sdiff.1 hNZ).1).2.1
      have hNM0 := (mem_sdiff.1 hNZ).2
      have hNnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hNZ).1
      simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, or_self, ↓reduceIte, hMY, hNL, hNM0, hNnotY]
      exact shiftC1_ne_shiftC2 _ _
    · have hML := (mem_filter.1 (mem_sdiff.1 hMZ).1).2.1
      have hMM0 := (mem_sdiff.1 hMZ).2
      have hMnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hMZ).1
      simp only [c0, hML, hMM0, or_self, ↓reduceIte, hMnotY, true_or]
      exact shiftC2_ne_zero _
    · have hML := (mem_filter.1 (mem_sdiff.1 hMZ).1).2.1
      have hMM0 := (mem_sdiff.1 hMZ).2
      have hMnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hMZ).1
      simp only [c0, hML, hMM0, or_self, ↓reduceIte, hMnotY, hN0, or_true]
      exact shiftC2_ne_zero _
    · have hML := (mem_filter.1 (mem_sdiff.1 hMZ).1).2.1
      have hMM0 := (mem_sdiff.1 hMZ).2
      have hMnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hMZ).1
      simp only [c0, hML, hMM0, or_self, ↓reduceIte, hMnotY, (mem_filter.1 hNY).2.1,
        hHY_not_M0 N hNY, hNY]
      exact (shiftC1_ne_shiftC2 _ _).symm
    · have hML := (mem_filter.1 (mem_sdiff.1 hMZ).1).2.1
      have hMM0 := (mem_sdiff.1 hMZ).2
      have hMnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hMZ).1
      have hNL := (mem_filter.1 (mem_sdiff.1 hNZ).1).2.1
      have hNM0 := (mem_sdiff.1 hNZ).2
      have hNnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hNZ).1
      simp only [c0, hML, hMM0, hNL, hNM0, or_self, ↓reduceIte, hMnotY, hNnotY]
      exact fun h => hcHZ_prop M hMZ N hNZ hne hnd (shiftC2_inj h)
  -- Geldigheid van cp op Pr:
  have hAZ_of_PrZ : ∀ e ∈ PrZ, e.1 ∈ AZ := fun e he => by
    obtain ⟨heE, hz⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨(mem_E.1 heE).1, ?_⟩
    rcases hz with h | h
    · exact Or.inl (by rwa [← h])
    · exact Or.inr (by rwa [← h])
  have hproperP : ∀ e ∈ Pr, ∀ f ∈ Pr, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → cp e ≠ cp f := by
    intro e he f hf hne hadj
    rcases mem_union.1 he with heX | heZ <;> rcases mem_union.1 hf with hfX | hfZ
    · simp only [cp, heX, hfX, ↓reduceIte]
      exact fun h => hPrEx_proper e heX f hfX hne hadj (shiftC1_inj h)
    · have hfnotX := disjoint_right.1 hPr_disj hfZ
      have h2ne : e.2 ≠ f.2 := by
        have := (mem_filter.1 (hPrEx_sub heX)).2
        rcases (mem_filter.1 hfZ).2 with h | h <;> rw [h]
        · exact this.1
        · exact this.2
      have h1eq : e.1 = f.1 := hadj.resolve_right h2ne
      have hfA : f.1 ∈ AZ := hAZ_of_PrZ f hfZ
      have hex_in : cEx e ∈ cols1 f.1 :=
        mem_union_right _ (mem_image.2 ⟨e, mem_filter.2 ⟨heX, h1eq⟩, rfl⟩)
      simp only [cp, heX, hfnotX, ↓reduceIte]
      split_ifs
      · exact fun h => (hf_ok f.1 hfA).1 (shiftC1_inj h ▸ hex_in)
      · exact fun h => (hf_ok f.1 hfA).2.1 (shiftC1_inj h ▸ hex_in)
    · have henotX := disjoint_right.1 hPr_disj heZ
      have h2ne : e.2 ≠ f.2 := by
        have := (mem_filter.1 (hPrEx_sub hfX)).2
        rcases (mem_filter.1 heZ).2 with h | h <;> rw [h]
        · exact this.1.symm
        · exact this.2.symm
      have h1eq : e.1 = f.1 := hadj.resolve_right h2ne
      have heA : e.1 ∈ AZ := hAZ_of_PrZ e heZ
      have hex_in : cEx f ∈ cols1 e.1 :=
        mem_union_right _ (mem_image.2 ⟨f, mem_filter.2 ⟨hfX, h1eq.symm⟩, rfl⟩)
      simp only [cp, henotX, hfX, ↓reduceIte]
      split_ifs
      · exact fun h => (hf_ok e.1 heA).1 ((shiftC1_inj h).symm ▸ hex_in)
      · exact fun h => (hf_ok e.1 heA).2.1 ((shiftC1_inj h).symm ▸ hex_in)
    · have henotX := disjoint_right.1 hPr_disj heZ
      have hfnotX := disjoint_right.1 hPr_disj hfZ
      have heA := hAZ_of_PrZ e heZ; have hfA := hAZ_of_PrZ f hfZ
      simp only [cp, henotX, hfnotX, ↓reduceIte]
      rcases (mem_filter.1 heZ).2 with he1 | he2 <;> rcases (mem_filter.1 hfZ).2 with hf1 | hf2
      · have h1ne : e.1 ≠ f.1 := fun h => hne (Prod.ext h (he1.trans hf1.symm))
        simp only [he1, hf1, ↓reduceIte]
        exact fun h => hf0_inj e.1 heA f.1 hfA h1ne (shiftC1_inj h)
      · have h2ne : e.2 ≠ f.2 := by rw [he1, hf2]; exact hzne
        have h1eq : e.1 = f.1 := hadj.resolve_right h2ne
        simp only [he1, hf2, hzne.symm, ↓reduceIte, h1eq]
        exact fun h => (hf_ok f.1 hfA).2.2 (shiftC1_inj h)
      · have h2ne : e.2 ≠ f.2 := by rw [he2, hf1]; exact hzne.symm
        have h1eq : e.1 = f.1 := hadj.resolve_right h2ne
        simp only [he2, hf1, hzne.symm, ↓reduceIte, h1eq]
        exact fun h => (hf_ok f.1 hfA).2.2 (shiftC1_inj h).symm
      · have h1ne : e.1 ≠ f.1 := fun h => hne (Prod.ext h (he2.trans hf2.symm))
        simp only [he2, hf2, hzne.symm, ↓reduceIte]
        exact fun h => hf1_inj e.1 heA f.1 hfA h1ne (shiftC1_inj h)
  -- Gemengde voorwaarde tussen Pr en Hp F L:
  have hcp_isC1 : ∀ e ∈ Pr, ∃ c : Fin 6, cp e = shiftC1 c := fun e _ => by
    unfold cp; split_ifs <;> exact ⟨_, rfl⟩
  have hmixed : ∀ e ∈ Pr, ∀ M ∈ Hp F L, (e.1 ∈ M ∨ e.2 ∈ M) → c0 M ≠ cp e := by
    intro e he M hM hinc
    obtain ⟨ce, hce⟩ := hcp_isC1 e he
    rcases hHp_part M hM with rfl | hM0 | hMY | hMZ
    · simp only [c0, true_or, ↓reduceIte, hce]; exact (shiftC1_ne_zero ce).symm
    · simp only [c0, hM0, or_true, ↓reduceIte, hce]; exact (shiftC1_ne_zero ce).symm
    · simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, or_self, ↓reduceIte, hMY]
      rcases mem_union.1 he with heX | heZ
      · simp only [cp, heX, ↓reduceIte]
        exact fun h => hPrEx_mixed e heX M hMY hinc (shiftC1_inj h)
      · have henotX := disjoint_right.1 hPr_disj heZ
        have h2notM : e.2 ∉ M := by
          have := (mem_filter.1 hMY).2.2
          rcases (mem_filter.1 heZ).2 with h | h <;> rw [h]
          · exact this.1
          · exact this.2
        have h1inM : e.1 ∈ M := hinc.resolve_right h2notM
        have hMAnc : M ∈ Anc F L := by
          rcases hp_cases hM with rfl | hA | hO
          · exact absurd rfl (mem_filter.1 hMY).2.1
          · exact hA
          · exact absurd (mem_E.1 (hPr_sub he)).1 (disjoint_left.1 (mem_filter.1 hO).2 h1inM)
        have hM_cols1 : cY M ∈ cols1 e.1 :=
          mem_union_left _ (mem_image.2 ⟨M, mem_filter.2 ⟨mem_thru.2 ⟨hMAnc, h1inM⟩,
            (mem_filter.1 hMY).2.2⟩, rfl⟩)
        have heA := hAZ_of_PrZ e heZ
        simp only [cp, henotX, ↓reduceIte]
        split_ifs
        · exact fun h => (hf_ok e.1 heA).1 ((shiftC1_inj h) ▸ hM_cols1)
        · exact fun h => (hf_ok e.1 heA).2.1 ((shiftC1_inj h) ▸ hM_cols1)
    · have hML := (mem_filter.1 (mem_sdiff.1 hMZ).1).2.1
      have hMM0 := (mem_sdiff.1 hMZ).2
      have hMnotY := disjoint_right.1 hHY_HZ_disj (mem_sdiff.1 hMZ).1
      simp only [c0, hML, hMM0, or_self, ↓reduceIte, hMnotY, hce]
      exact (shiftC1_ne_shiftC2 ce _).symm
  -- Stap 4: verifieer (R) en (L) via duivenhok in C₁ = {1..6} + kleur 0 op M₀, en roep assemble5 aan!
  have hE_sdiff : E F L \ Pr = (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂) \ PrEx := by
    ext e; simp only [Pr, PrZ, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨heE, hnot⟩; push Not at hnot
      exact ⟨⟨heE, hnot.2 heE⟩, hnot.1⟩
    · rintro ⟨⟨heE, h1, h2⟩, hnotX⟩
      exact ⟨heE, fun h => h.elim hnotX (fun hZ => hZ.2.elim h1 h2)⟩
  -- Hulp: exacte aantallen pa Pr a, qx Pr y, en ondergrens op #(colsP a ∩ colsP y)!
  have hov_lb : ∀ e ∈ E F L \ Pr,
      let a := e.1
      let y := e.2
      let r1 := ((thru (Anc F L) a).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card
      let pZ := ((E F L).filter (fun f => f.1 = a ∧ (f.2 = z₁ ∨ f.2 = z₂))).card
      let exA := (PrEx.filter (fun f => f.1 = a)).card
      let dY := ((thru (Hp F L) y).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card
      let qY := (PrEx.filter (fun f => f.2 = y)).card
      let ov0 := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      ov0 + (r1 + pZ + exA + dY + qY - 6) ≤ (colsP F L c0 Pr cp a ∩ colsP F L c0 Pr cp y).card ∧
      pa Pr a = pZ + exA ∧ qx Pr y = qY := by
    intro e he
    have he' : e ∈ (E F L).filter (fun e => e.2 ≠ z₁ ∧ e.2 ≠ z₂) \ PrEx := hE_sdiff ▸ he
    have haL : e.1 ∈ L := (mem_E.1 (mem_sdiff.1 he).1).1
    have hyL : e.2 ∉ L := (mem_E.1 (mem_sdiff.1 he).1).2.1
    have hy1 : e.2 ≠ z₁ := (mem_filter.1 (mem_sdiff.1 he').1).2.1
    have hy2 : e.2 ≠ z₂ := (mem_filter.1 (mem_sdiff.1 he').1).2.2
    -- pa Pr a = pZ + exA
    have hpa : pa Pr e.1 = ((E F L).filter (fun f => f.1 = e.1 ∧ (f.2 = z₁ ∨ f.2 = z₂))).card +
        (PrEx.filter (fun f => f.1 = e.1)).card := by
      unfold pa
      rw [show Pr.filter (fun f => f.1 = e.1) =
          PrEx.filter (fun f => f.1 = e.1) ∪ PrZ.filter (fun f => f.1 = e.1) by
        rw [← filter_union], card_union_of_disjoint (disjoint_filter_filter hPr_disj), add_comm]
      have hZ_eq : PrZ.filter (fun f => f.1 = e.1) =
          (E F L).filter (fun f => f.1 = e.1 ∧ (f.2 = z₁ ∨ f.2 = z₂)) := by
        ext f; simp only [PrZ, mem_filter]; tauto
      rw [hZ_eq]
    -- qx Pr y = qY
    have hqx : qx Pr e.2 = (PrEx.filter (fun f => f.2 = e.2)).card := by
      unfold qx; congr 1; ext f
      simp only [Pr, PrZ, mem_union, mem_filter]
      constructor
      · rintro ⟨h | ⟨_, h | h⟩, h2⟩
        · exact ⟨h, h2⟩
        · exact absurd (h.symm.trans h2) hy1.symm
        · exact absurd (h.symm.trans h2) hy2.symm
      · rintro ⟨h, h2⟩; exact ⟨Or.inl h, h2⟩
    -- Kleuren van a en y in C₁ := univ.image shiftC1 (|C₁| = 6)
    let C1 : Finset (Fin 13) := univ.image shiftC1
    have hC1_card : C1.card = 6 := by
      rw [card_image_of_injective _ shiftC1_inj, card_univ, Fintype.card_fin]
    have h0_not_C1 : (0 : Fin 13) ∉ C1 := by
      intro h; obtain ⟨c, -, hc⟩ := mem_image.1 h; exact shiftC1_ne_zero c hc
    let SA : Finset (Fin 13) :=
      ((thru (Anc F L) e.1).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).image c0 ∪
        (Pr.filter (fun f => f.1 = e.1)).image cp
    let SY : Finset (Fin 13) :=
      ((thru (Hp F L) e.2).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).image c0 ∪
        (PrEx.filter (fun f => f.2 = e.2)).image cp
    have hSA_sub_C1 : SA ⊆ C1 := by
      intro x hx; rcases mem_union.1 hx with h1 | h2
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 h1
        have hMA := (mem_thru.1 (mem_filter.1 hM).1).1
        have hMY : M ∈ HY := mem_filter.2 ⟨anc_subset_hp hMA, (mem_filter.1 hMA).2.1, (mem_filter.1 hM).2⟩
        simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, or_self, ↓reduceIte, hMY]
        exact mem_image.2 ⟨cY M, mem_univ _, rfl⟩
      · obtain ⟨f, hf, rfl⟩ := mem_image.1 h2
        obtain ⟨cf, hcf⟩ := hcp_isC1 f (mem_filter.1 hf).1
        rw [hcf]; exact mem_image.2 ⟨cf, mem_univ _, rfl⟩
    have hSY_sub_C1 : SY ⊆ C1 := by
      intro x hx; rcases mem_union.1 hx with h1 | h2
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 h1
        have hMY : M ∈ HY := mem_filter.2 ⟨(mem_thru.1 (mem_filter.1 hM).1).1, (mem_filter.1 hM).2⟩
        simp only [c0, (mem_filter.1 hMY).2.1, hHY_not_M0 M hMY, or_self, ↓reduceIte, hMY]
        exact mem_image.2 ⟨cY M, mem_univ _, rfl⟩
      · obtain ⟨f, hf, rfl⟩ := mem_image.1 h2
        obtain ⟨cf, hcf⟩ := hcp_isC1 f (mem_union_left _ (mem_filter.1 hf).1)
        rw [hcf]; exact mem_image.2 ⟨cf, mem_univ _, rfl⟩
    have hSA_sub_cols : SA ⊆ colsP F L c0 Pr cp e.1 := by
      intro x hx; rcases mem_union.1 hx with h1 | h2
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 h1
        exact mem_union_left _ (mem_image.2 ⟨M, mem_thru.2
          ⟨anc_subset_hp (mem_thru.1 (mem_filter.1 hM).1).1, (mem_thru.1 (mem_filter.1 hM).1).2⟩, rfl⟩)
      · obtain ⟨f, hf, rfl⟩ := mem_image.1 h2
        exact mem_union_right _ (mem_image.2 ⟨f, mem_filter.2 ⟨(mem_filter.1 hf).1, Or.inl (mem_filter.1 hf).2⟩, rfl⟩)
    have hSY_sub_cols : SY ⊆ colsP F L c0 Pr cp e.2 := by
      intro x hx; rcases mem_union.1 hx with h1 | h2
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 h1
        exact mem_union_left _ (mem_image.2 ⟨M, (mem_filter.1 hM).1, rfl⟩)
      · obtain ⟨f, hf, rfl⟩ := mem_image.1 h2
        exact mem_union_right _ (mem_image.2 ⟨f, mem_filter.2
          ⟨mem_union_left _ (mem_filter.1 hf).1, Or.inr (mem_filter.1 hf).2⟩, rfl⟩)
    have hSA_card : SA.card = ((thru (Anc F L) e.1).filter (fun M => z₁ ∉ M ∧ z₂ ∉ M)).card + pa Pr e.1 := by
      rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]; rfl
      · intro f hf g' hg' hEq; by_contra hne
        exact hproperP f (mem_filter.1 hf).1 g' (mem_filter.1 hg').1 hne
          (Or.inl ((mem_filter.1 hf).2.trans (mem_filter.1 hg').2.symm)) hEq
      · intro M hM N hN hEq; by_contra hne
        exact hproper M (anc_subset_hp (mem_thru.1 (mem_filter.1 hM).1).1)
          N (anc_subset_hp (mem_thru.1 (mem_filter.1 hN).1).1) hne
          (not_disjoint_iff.2 ⟨e.1, (mem_thru.1 (mem_filter.1 hM).1).2, (mem_thru.1 (mem_filter.1 hN).1).2⟩) hEq
      · rw [disjoint_left]; intro x h1 h2
        obtain ⟨M, hM, rfl⟩ := mem_image.1 h1
        obtain ⟨f, hf, hEq⟩ := mem_image.1 h2
        exact hmixed f (mem_filter.1 hf).1 M (anc_subset_hp (mem_thru.1 (mem_filter.1 hM).1).1)
          (Or.inl ((mem_filter.1 hf).2.symm ▸ (mem_thru.1 (mem_filter.1 hM).1).2)) hEq.symm
    have hSY_card : SY.card =
        ((thru (Hp F L) e.2).filter (fun M => M ≠ L ∧ z₁ ∉ M ∧ z₂ ∉ M)).card +
        (PrEx.filter (fun f => f.2 = e.2)).card := by
      rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
      · intro f hf g' hg' hEq; by_contra hne
        exact hproperP f (mem_union_left _ (mem_filter.1 hf).1) g' (mem_union_left _ (mem_filter.1 hg').1) hne
          (Or.inr ((mem_filter.1 hf).2.trans (mem_filter.1 hg').2.symm)) hEq
      · intro M hM N hN hEq; by_contra hne
        exact hproper M (mem_thru.1 (mem_filter.1 hM).1).1 N (mem_thru.1 (mem_filter.1 hN).1).1 hne
          (not_disjoint_iff.2 ⟨e.2, (mem_thru.1 (mem_filter.1 hM).1).2, (mem_thru.1 (mem_filter.1 hN).1).2⟩) hEq
      · rw [disjoint_left]; intro x h1 h2
        obtain ⟨M, hM, rfl⟩ := mem_image.1 h1
        obtain ⟨f, hf, hEq⟩ := mem_image.1 h2
        exact hmixed f (mem_union_left _ (mem_filter.1 hf).1) M (mem_thru.1 (mem_filter.1 hM).1).1
          (Or.inr ((mem_filter.1 hf).2.symm ▸ (mem_thru.1 (mem_filter.1 hM).1).2)) hEq.symm
    have hinter_C1 : SA.card + SY.card - 6 ≤ (SA ∩ SY).card := by
      have hu := card_union_add_card_inter SA SY
      have hle6 : (SA ∪ SY).card ≤ 6 := hC1_card ▸ card_le_card (union_subset hSA_sub_C1 hSY_sub_C1)
      omega
    have h0_in_a : (0 : Fin 13) ∈ colsP F L c0 Pr cp e.1 :=
      mem_union_left _ (mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, haL⟩, by simp [c0]⟩)
    refine ⟨?_, hpa, hqx⟩
    by_cases hM0y : ∃ M ∈ M₀, e.2 ∈ M
    · obtain ⟨M, hMM0, hyM⟩ := hM0y
      have h0_in_y : (0 : Fin 13) ∈ colsP F L c0 Pr cp e.2 :=
        mem_union_left _ (mem_image.2 ⟨M, mem_thru.2 ⟨(mem_filter.1 (hM₀_sub hMM0)).1, hyM⟩,
          by simp [c0, hMM0]⟩)
      have hsub : insert (0 : Fin 13) (SA ∩ SY) ⊆ colsP F L c0 Pr cp e.1 ∩ colsP F L c0 Pr cp e.2 :=
        insert_subset (mem_inter.2 ⟨h0_in_a, h0_in_y⟩) (inter_subset_inter hSA_sub_cols hSY_sub_cols)
      have h0not : (0 : Fin 13) ∉ SA ∩ SY := fun h => h0_not_C1 (hSA_sub_C1 (mem_inter.1 h).1)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem h0not] at hle
      have hM0ex : ∃ M ∈ M₀, e.2 ∈ M := ⟨M, hMM0, hyM⟩
      simp only [hM0ex, ↓reduceIte]
      omega
    · have hle := card_le_card (inter_subset_inter hSA_sub_cols hSY_sub_cols)
      simp only [hM0y, ↓reduceIte]
      omega
  refine assemble5 g hL h5 c0 Pr hPr_sub cp hproper hproperP hmixed ?_ ?_
  · intro e he
    obtain ⟨hov, hpa, _⟩ := hov_lb e he
    have hLR_e := (hLR e (hE_sdiff ▸ he)).1
    omega
  · intro e he
    obtain ⟨hov, _, hqx⟩ := hov_lb e he
    have hLR_e := (hLR e (hE_sdiff ▸ he)).2
    omega

end EFL13Rank5
