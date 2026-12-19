module
public import EFL13.C9.LLPre
public import EFL13.LLDemand
public import EFL13.PairCompletion
@[expose] public section

/-!
# Eén-fase-uitbreidingscriterium voor rang 5 (`Assemble5`)

Antigravity — Gemini 4 Neon (Extra High), 9 december 2026. Privé en lokaal.

Formaliseert Lemma 0.1 en Lemma 0.2 uit `BEWIJS.md`:
* `left_budget5`: `degL (E F L) a + 2 * r F L a + ex F L a = 8` voor elke `a ∈ L` (`|L| = 5`).
* `right_budget5`: `degR (E F L) x + α F L x = 5` voor elke `x ∉ L` (`|L| = 5`).
* `outside_budget5`: `d F L x ≤ 7` voor elke `x ∉ L`.
* `assemble5`: algemene rang-5-versie van `LL.assemble6` bovenop `LL.extend_pre` en
  `BKW.list_edge_colouring`, zonder beperking op `Pr ⊆ E F L` of `f`.
-/

namespace EFL13Rank5
open Finset LL

variable {F : Finset Line} {L : Line}

/-- Aantal verankerde lijnen door een buitenpunt `x`. -/
def α (F : Finset Line) (L : Line) (x : P) : ℕ := (thru (Anc F L) x).card

/-- Totale buitengraad `d(x) = α(x) + o(x)` van een buitenpunt `x`. -/
def d (F : Finset Line) (L : Line) (x : P) : ℕ := α F L x + o F L x

/-- Overschot `ex(a) = ∑_{M ∈ Anc(a)} (|M \ L| - 2)` op anker `a ∈ L`. -/
def ex (F : Finset Line) (L : Line) (a : P) : ℕ :=
  ∑ M ∈ thru (Anc F L) a, ((M \ L).card - 2)

/-- Aantal voorgekleurde kruisparen in `Pr` door anker `a`. -/
def pa (Pr : Finset (P × P)) (a : P) : ℕ := (Pr.filter (fun e => e.1 = a)).card

/-- Aantal voorgekleurde kruisparen in `Pr` door buitenpunt `x`. -/
def qx (Pr : Finset (P × P)) (x : P) : ℕ := (Pr.filter (fun e => e.2 = x)).card

/-- Hoge-graad-buitenpunten `H67 = {x ∈ X : d(x) ≥ 6}`. -/
def H67 (F : Finset Line) (L : Line) : Finset P :=
  (univ \ L).filter (fun x => 6 ≤ d F L x)

/-- Ongebruikte ankers `U = {a ∈ L : r(a) = 0}`. -/
def U (F : Finset Line) (L : Line) : Finset P :=
  L.filter (fun a => r F L a = 0)

/-- Onverankerde buitenpunten `A0 = {x ∈ X : α(x) = 0}`. -/
def A0 (F : Finset Line) (L : Line) : Finset P :=
  (univ \ L).filter (fun x => α F L x = 0)

/-- Aantal lijnen in `F` van exacte lengte `k`. -/
def countL (F : Finset Line) (k : ℕ) : ℕ := (F.filter (fun M => M.card = k)).card

theorem card_outside_eight (h5 : L.card = 5) : (univ \ L).card = 8 := by
  rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, h5]

theorem outside_budget5 (g : Space F) (h5 : L.card = 5) {x : P} (hx : x ∉ L) :
    d F L x ≤ 7 := by
  have hb := outside_budget g hx
  rw [card_outside_eight h5] at hb
  unfold d α
  omega

/-- Exact linkerbudget op een 5-lijn `L`: `degL (E F L) a + 2 * r F L a + ex F L a = 8`. -/
theorem left_budget5 (g : Space F) (hL : L ∈ F) (h5 : L.card = 5) {a : P} (ha : a ∈ L) :
    BKW.degL (E F L) a + 2 * r F L a + ex F L a = 8 := by
  rw [degL_eq ha]
  set A := (univ \ L).filter (fun y => ({a, y} : Line) ∈ F)
  set T := thru (Anc F L) a
  have inF : ∀ M ∈ T, M ∈ F := fun M hM => (mem_filter.1 (mem_thru.1 hM).1).1
  have pd : (T : Set Line).PairwiseDisjoint (· \ L) := by
    intro M hM N hN ne
    rw [Function.onFun, disjoint_left]
    intro y yM yN
    exact ne (g.eq (inF M hM) (inF N hN)
      (show a ≠ y from fun e => (mem_sdiff.1 yM).2 (e ▸ ha))
      (mem_thru.1 hM).2 (mem_sdiff.1 yM).1 (mem_thru.1 hN).2 (mem_sdiff.1 yN).1)
  have hdisj : Disjoint A (T.biUnion (· \ L)) := by
    rw [disjoint_left]
    intro y hyA hyB
    obtain ⟨M, hM, hyM⟩ := mem_biUnion.1 hyB
    exact not_pair g (mem_thru.1 hM).1 ha (mem_sdiff.1 hyM).2 (mem_thru.1 hM).2
      (mem_sdiff.1 hyM).1 (mem_filter.1 hyA).2
  have hunion : A ∪ T.biUnion (· \ L) = univ \ L := by
    ext y
    constructor
    · intro hy
      rcases mem_union.1 hy with h | h
      · exact (mem_filter.1 h).1
      · obtain ⟨M, -, hyM⟩ := mem_biUnion.1 h
        exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hyM).2⟩
    · intro hy
      have hyL : y ∉ L := (mem_sdiff.1 hy).2
      rcases pair_or_anc g hL ha hyL with hp | ⟨M, hMA, haM, hyM⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hy, hp⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨M, mem_thru.2 ⟨hMA, haM⟩, mem_sdiff.2 ⟨hyM, hyL⟩⟩)
  have hcard : A.card + (T.biUnion (· \ L)).card = 8 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_outside_eight h5]
  have hsum : (T.biUnion (· \ L)).card = 2 * r F L a + ex F L a := by
    rw [card_biUnion pd]
    unfold r ex
    have hsplit : ∑ M ∈ T, (M \ L).card = ∑ M ∈ T, (2 + ((M \ L).card - 2)) := by
      refine sum_congr rfl fun M hM => ?_
      have h2 : 2 ≤ (M \ L).card := (mem_filter.1 (mem_thru.1 hM).1).2.2.2
      omega
    rw [hsplit, sum_add_distrib, sum_const]
    show T.card * 2 + ∑ M ∈ T, ((M \ L).card - 2) = 2 * T.card + ∑ M ∈ T, ((M \ L).card - 2)
    omega
  omega

/-- Exact rechterbudget op een 5-lijn `L`: `degR (E F L) x + α F L x = 5`. -/
theorem right_budget5 (g : Space F) (hL : L ∈ F) (h5 : L.card = 5) {x : P} (hx : x ∉ L) :
    BKW.degR (E F L) x + α F L x = 5 := by
  rw [degR_eq hx]
  unfold α
  set A := L.filter (fun a => ({a, x} : Line) ∈ F)
  set B := (thru (Anc F L) x).image (fun M => pick (M ∩ L))
  have meet : ∀ M ∈ thru (Anc F L) x, (M ∩ L).Nonempty := fun M hM =>
    not_disjoint_iff_nonempty_inter.1 (mem_filter.1 (mem_thru.1 hM).1).2.2.1
  have hB : B.card = (thru (Anc F L) x).card := by
    apply card_image_of_injOn
    intro M hM N hN h
    have pM := pick_mem (meet M hM)
    have pN := pick_mem (meet N hN)
    simp only at h
    rw [← h] at pN
    exact g.eq (mem_filter.1 (mem_thru.1 hM).1).1 (mem_filter.1 (mem_thru.1 hN).1).1
      (show pick (M ∩ L) ≠ x from fun e => hx (e ▸ (mem_inter.1 pM).2))
      (mem_inter.1 pM).1 (mem_thru.1 hM).2 (mem_inter.1 pN).1 (mem_thru.1 hN).2
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro a haA haB
    obtain ⟨M, hM, rfl⟩ := mem_image.1 haB
    have pM := pick_mem (meet M hM)
    exact not_pair g (mem_thru.1 hM).1 (mem_inter.1 pM).2 hx (mem_inter.1 pM).1
      (mem_thru.1 hM).2 (mem_filter.1 haA).2
  have hunion : A ∪ B = L := by
    ext a
    constructor
    · intro ha
      rcases mem_union.1 ha with h | h
      · exact (mem_filter.1 h).1
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 h
        exact (mem_inter.1 (pick_mem (meet M hM))).2
    · intro ha
      rcases pair_or_anc g hL ha hx with hp | ⟨M, hMA, haM, hxM⟩
      · exact mem_union_left _ (mem_filter.2 ⟨ha, hp⟩)
      · apply mem_union_right
        refine mem_image.2 ⟨M, mem_thru.2 ⟨hMA, hxM⟩, ?_⟩
        have hM1 := meet_le g hL (mem_filter.1 hMA).1 (mem_filter.1 hMA).2.1
        have hpm := pick_mem (meet M (mem_thru.2 ⟨hMA, hxM⟩))
        exact card_le_one.1 hM1 _ hpm _ (mem_inter.2 ⟨haM, ha⟩)
  rw [← hB, ← card_union_of_disjoint hdisj, hunion, h5]

theorem r_le_four (g : Space F) (hL : L ∈ F) (h5 : L.card = 5) {a : P} (ha : a ∈ L) :
    r F L a ≤ 4 := by
  have := left_budget5 g hL h5 ha
  omega

theorem r_le_three_of_cross (g : Space F) (hL : L ∈ F) (h5 : L.card = 5) {a x : P}
    (he : (a, x) ∈ E F L) : r F L a ≤ 3 := by
  have ha : a ∈ L := (mem_E.1 he).1
  have hpos : 0 < BKW.degL (E F L) a :=
    card_pos.2 ⟨(a, x), mem_filter.2 ⟨he, rfl⟩⟩
  have := left_budget5 g hL h5 ha
  omega

theorem degL_sdiff_add_pa {Pr : Finset (P × P)} (hPr : Pr ⊆ E F L) (a : P) :
    BKW.degL (E F L \ Pr) a + pa Pr a = BKW.degL (E F L) a := by
  unfold BKW.degL pa
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨⟨hE, _⟩, h1⟩ | ⟨hP, h1⟩)
      · exact ⟨hE, h1⟩
      · exact ⟨hPr hP, h1⟩
    · rintro ⟨hE, h1⟩
      by_cases hP : e ∈ Pr
      · exact Or.inr ⟨hP, h1⟩
      · exact Or.inl ⟨⟨hE, hP⟩, h1⟩
  · rw [disjoint_left]
    intro e h1 h2
    exact (mem_sdiff.1 (mem_filter.1 h1).1).2 (mem_filter.1 h2).1

theorem degR_sdiff_add_qx {Pr : Finset (P × P)} (hPr : Pr ⊆ E F L) (x : P) :
    BKW.degR (E F L \ Pr) x + qx Pr x = BKW.degR (E F L) x := by
  unfold BKW.degR qx
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨⟨hE, _⟩, h2⟩ | ⟨hP, h2⟩)
      · exact ⟨hE, h2⟩
      · exact ⟨hPr hP, h2⟩
    · rintro ⟨hE, h2⟩
      by_cases hP : e ∈ Pr
      · exact Or.inr ⟨hP, h2⟩
      · exact Or.inl ⟨⟨hE, hP⟩, h2⟩
  · rw [disjoint_left]
    intro e h1 h2
    exact (mem_sdiff.1 (mem_filter.1 h1).1).2 (mem_filter.1 h2).1

theorem colsP_left_le {Pr : Finset (P × P)} (hPr : Pr ⊆ E F L)
    (c0 : Line → Fin 13) (cp : P × P → Fin 13) {a : P} (ha : a ∈ L) :
    (colsP F L c0 Pr cp a).card ≤ 1 + r F L a + pa Pr a := by
  unfold colsP pa
  have h1 := card_union_le (cols F L c0 a) ((Pr.filter (fun e => e.1 = a ∨ e.2 = a)).image cp)
  have h2 := cols_left (F := F) c0 ha
  have h3 : (Pr.filter (fun e => e.1 = a ∨ e.2 = a)) = Pr.filter (fun e => e.1 = a) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, h | h⟩
      · exact ⟨he, h⟩
      · exact absurd (h ▸ (mem_E.1 (hPr he)).2.1) (not_not.2 ha)
    · rintro ⟨he, h⟩
      exact ⟨he, Or.inl h⟩
  have h4 : ((Pr.filter (fun e => e.1 = a ∨ e.2 = a)).image cp).card ≤
      (Pr.filter (fun e => e.1 = a)).card := by
    rw [h3]; exact card_image_le
  omega

theorem colsP_right_le {Pr : Finset (P × P)} (hPr : Pr ⊆ E F L)
    (c0 : Line → Fin 13) (cp : P × P → Fin 13) {x : P} (hx : x ∉ L) :
    (colsP F L c0 Pr cp x).card ≤ d F L x + qx Pr x := by
  unfold colsP d α qx
  have h1 := card_union_le (cols F L c0 x) ((Pr.filter (fun e => e.1 = x ∨ e.2 = x)).image cp)
  have h2 := cols_right (F := F) c0 hx
  have h3 : (Pr.filter (fun e => e.1 = x ∨ e.2 = x)) = Pr.filter (fun e => e.2 = x) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, h | h⟩
      · exact absurd (h ▸ (mem_E.1 (hPr he)).1) hx
      · exact ⟨he, h⟩
    · rintro ⟨he, h⟩
      exact ⟨he, Or.inr h⟩
  have h4 : ((Pr.filter (fun e => e.1 = x ∨ e.2 = x)).image cp).card ≤
      (Pr.filter (fun e => e.2 = x)).card := by
    rw [h3]; exact card_image_le
  omega

/-- **Lemma 0.2 (`assemble5`):**
Eén-fase-uitbreidingscriterium voor een 5-lijn `L` op 13 punten met willekeurige
voorgekleurde kruisranden `Pr ⊆ E F L` en kleuring `(c0, cp)` in `Fin 13`. -/
theorem assemble5 (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (c0 : Line → Fin 13) (Pr : Finset (P × P)) (hPr : Pr ⊆ E F L) (cp : P × P → Fin 13)
    (proper : ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c0 M ≠ c0 N)
    (properP : ∀ e ∈ Pr, ∀ f ∈ Pr, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → cp e ≠ cp f)
    (mixed : ∀ e ∈ Pr, ∀ M ∈ Hp F L, (e.1 ∈ M ∨ e.2 ∈ M) → c0 M ≠ cp e)
    (hR : ∀ e ∈ E F L \ Pr,
      r F L e.1 + pa Pr e.1 + o F L e.2 ≤
        7 + (colsP F L c0 Pr cp e.1 ∩ colsP F L c0 Pr cp e.2).card)
    (hL_cond : ∀ e ∈ E F L \ Pr,
      d F L e.2 + qx Pr e.2 ≤
        4 + r F L e.1 + ex F L e.1 + (colsP F L c0 Pr cp e.1 ∩ colsP F L c0 Pr cp e.2).card) :
    EFL13Completion.Colorable F := by
  apply extend_pre g hL c0 Pr cp proper properP mixed
  rintro ⟨a, x⟩ he
  obtain ⟨heE, _⟩ := mem_sdiff.1 he
  obtain ⟨haL, hxL, _⟩ := mem_E.1 heE
  simp only
  have hcu : (univ \ (colsP F L c0 Pr cp a ∪ colsP F L c0 Pr cp x)).card =
      13 - (colsP F L c0 Pr cp a ∪ colsP F L c0 Pr cp x).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hu := card_union_add_card_inter (colsP F L c0 Pr cp a) (colsP F L c0 Pr cp x)
  have hcA := colsP_left_le hPr c0 cp haL
  have hcX := colsP_right_le hPr c0 cp hxL
  have hLb := left_budget5 g hL h5 haL
  have hRb := right_budget5 g hL h5 hxL
  have hdL := degL_sdiff_add_pa hPr a
  have hdR := degR_sdiff_add_qx hPr x
  have hR_e := hR (a, x) he
  have hL_e := hL_cond (a, x) he
  simp only at hR_e hL_e
  have hd_eq : d F L x = α F L x + o F L x := rfl
  rw [hcu]
  apply max_le <;> omega

end EFL13Rank5
