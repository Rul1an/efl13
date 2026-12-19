module
public import EFL13.Rank5Local.Assemble5
public import EFL13.LLGreedy
public import EFL13.C9.LLDegen
@[expose] public section

/-!
# A5 (restpredicaat) en een A4-tak (Pr = ∅) voor Deel I van rang 5 (Claude, privé)

Alles op dezelfde invoer als de kerncontrole: een familie `F : Finset Line` op `Fin 13`, de 5-lijn `L` en een
matching `M0` van buitenlijnen. De regel (DEEL1.md §1, v6/v7) bepaalt daaruit `Zhi`, `T`, `Zlo` en `PrRule`.

* `A5 F L M0`: er is een structureel tekort op `E \ Pr` (s_R > 0 of s_L > 0, met alleen kleur 0 als overlap),
  of een Z_lo-rand van `Pr` met negatieve kleurvrije BKW-ondergrens. Dit is precies `rest.py` / `meet19.c`.
* `DeelI F L M0`: de toegestane gegevens van Deel I (ruimte, |L| = 5, f = 1, q ≤ 4, |H67| ≤ 1, M0 een matching van
  buitenlijnen die T raken). De maximaliteit van het gewicht van M0 staat er apart in (`maxGewicht`).
* `a4_prleeg`: als `PrRule = ∅` en `¬ A5`, dan is F 13-kleurbaar, mits de geometrische degeneratievoorwaarde `Degen`
  (Lemma 1.2) geldt. Het bewijs loopt via `LL.greedy_deg` (kleuring van Hp met kleur 0 op L en M0) en `assemble5`.
-/

open Finset LL EFL13Rank5

namespace EFLA5

/-! ## De regel -/

section regel
variable (F : Finset Line) (L : Line) (M0 : Finset Line)

/-- Door M0 gedekte punten. -/
def covM (S : Finset Line) : Finset P := S.biUnion id

/-- Aantal ongebruikte ankers. -/
def u : ℕ := (L.filter (fun a => r F L a = 0)).card

/-- Grootste aantal verankerde lijnen door een anker. -/
def rmax : ℕ := L.sup (fun a => r F L a)

/-- Z_hi = H67 als een anker met r ≤ 2 het punt w mist, anders leeg. -/
def Zhi : Finset P :=
  if ∃ w ∈ H67 F L, ∃ a ∈ L, r F L a ≤ 2 ∧ (a, w) ∈ E F L then H67 F L else ∅

/-- T volgens v5/v6. -/
def T : Finset P :=
  if 0 < u F L then (univ \ L).filter (fun x => x ∉ Zhi F L ∧ d F L x = 5 ∧ α F L x < 5)
  else if 3 ≤ rmax F L ∨ (Zhi F L).Nonempty then
    (univ \ L).filter (fun x => x ∉ Zhi F L ∧ 4 ≤ o F L x ∧ α F L x < 5)
  else ∅

/-- Z_lo = T \ cov(M0) als u > 0, anders leeg. -/
def Zlo : Finset P := if 0 < u F L then T F L \ covM M0 else ∅

/-- De voorgekleurde kruisparen van de regel. -/
def PrRule : Finset (P × P) :=
  (E F L).filter (fun e => e.2 ∈ Zhi F L ∨ (e.2 ∈ Zlo F L M0 ∧ r F L e.1 ≤ 2))

/-- [x ∈ cov M0]. -/
def xc (x : P) : ℕ := if x ∈ covM M0 then 1 else 0

/-- [b heeft een w-rand in Pr]. -/
def hw (b : P) : ℕ := if ∃ w ∈ Zhi F L, (b, w) ∈ PrRule F L M0 then 1 else 0

/-- p_lo(b): Z_lo-randen van b in Pr. -/
def plo (b : P) : ℕ := ((PrRule F L M0).filter (fun e => e.1 = b ∧ e.2 ∈ Zlo F L M0)).card

/-- **A5**: de instantie is een rest-instantie. -/
def A5 : Prop :=
  (∃ e ∈ E F L \ PrRule F L M0,
      7 + xc M0 e.2 < r F L e.1 + pa (PrRule F L M0) e.1 + o F L e.2 ∨
      4 + r F L e.1 + ex F L e.1 + xc M0 e.2 < d F L e.2 + qx (PrRule F L M0) e.2) ∨
  (∃ e ∈ PrRule F L M0, e.2 ∈ Zlo F L M0 ∧
      7 < r F L e.1 + hw F L M0 e.1 + max (plo F L M0 e.1) (qx (PrRule F L M0) e.2))

/-- Gewicht van een punt (v6). -/
def gew (x : P) : ℕ :=
  if x ∉ T F L then 0
  else if u F L = 0 ∧ o F L x = 5 ∧ x ∉ H67 F L then 100
  else if d F L x = 5 ∨ o F L x = 5 then 10 else 1

/-- Gewicht van een matching. -/
def gewicht (S : Finset Line) : ℕ := ∑ x ∈ covM S, gew F L x

/-- Een matching van buitenlijnen die T raken. -/
def Matching (S : Finset Line) : Prop :=
  S ⊆ Out F L ∧ (∀ M ∈ S, ∀ N ∈ S, M ≠ N → Disjoint M N) ∧ (∀ M ∈ S, ¬ Disjoint M (T F L))

/-- M0 heeft maximaal gewicht onder alle zulke matchings. -/
def maxGewicht : Prop :=
  ∀ S ∈ (Out F L).powerset, Matching F L S → gewicht F L S ≤ gewicht F L M0

/-- **De toegestane gegevens van Deel I.** -/
def DeelI : Prop :=
  Space F ∧ L ∈ F ∧ L.card = 5 ∧ (∀ M ∈ F, M ≠ L → M.card ≤ 4) ∧ (F.filter (fun M => M.card = 4)).card ≤ 4 ∧
  (H67 F L).card ≤ 1 ∧ Matching F L M0 ∧ maxGewicht F L M0

end regel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

instance (F : Finset Line) (L : Line) (M0 : Finset Line) : Decidable (A5 F L M0) := by
  unfold A5; infer_instance

/-! ## Een A4-tak: Pr = ∅ -/

/-- **Open geometrische voorwaarde (Lemma 1.2 in degeneratievorm).** Elke niet-lege verzameling S van Hp-lijnen
buiten L en M0 heeft een lijn met minder dan 12 conflicten binnen S. -/
def Degen (F : Finset Line) (L : Line) (M0 : Finset Line) : Prop :=
  ∀ S ⊆ Hp F L \ insert L M0, S.Nonempty → ∃ M ∈ S, (S.filter (Conf M)).card < 12

/-- Kleuring van Hp met kleur 0 op L en M0, uit `Degen` via `greedy_deg`. -/
theorem kleur_hp {F : Finset Line} {L : Line} {M0 : Finset Line}
    (hM0L : ∀ M ∈ M0, Disjoint M L) (hM0 : ∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N)
    (hdeg : Degen F L M0) :
    ∃ c : Line → Fin 13, c L = 0 ∧ (∀ M ∈ M0, c M = 0) ∧
      ∀ M ∈ Hp F L, ∀ N ∈ Hp F L, M ≠ N → ¬ Disjoint M N → c M ≠ c N := by
  classical
  have hpal : (univ.erase (0 : Fin 13)).card = 12 := by decide
  obtain ⟨c, cfix, -, cprop⟩ := greedy_deg (Hp F L) (insert L M0) (fun _ => 0) (univ.erase 0) (fun _ => ∅)
    (by
      intro S hS hne
      obtain ⟨M, hM, hlt⟩ := hdeg S hS hne
      refine ⟨M, hM, ?_⟩
      have h0 : (univ.erase (0 : Fin 13)) ∩
          (((Hp F L).filter (fun N => N ∈ insert L M0 ∧ Conf M N)).image (fun _ => (0 : Fin 13)) ∪ ∅) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_inter.1 hk
        rcases mem_union.1 hk2 with h | h
        · obtain ⟨_, _, rfl⟩ := mem_image.1 h
          exact (mem_erase.1 hk1).1 rfl
        · exact notMem_empty _ h
      rw [h0, card_empty, hpal]
      omega)
    (by
      intro M _ N _ hM hN hC
      exfalso
      obtain ⟨hne, hnd⟩ := hC
      rcases mem_insert.1 hM with rfl | hM' <;> rcases mem_insert.1 hN with rfl | hN'
      · exact hne rfl
      · exact hnd (hM0L N hN').symm
      · exact hnd (hM0L M hM')
      · exact hnd (hM0 M hM' N hN' hne))
  refine ⟨c, cfix L (mem_insert_self _ _), fun M hM => cfix M (mem_insert_of_mem hM), ?_⟩
  intro M hM N hN hne hnd
  exact cprop M hM N hN ⟨hne, hnd⟩

/-- **A4, tak Pr = ∅.** Geen rest (¬A5) en Pr van de regel leeg: dan is F 13-kleurbaar, gegeven `Degen`. -/
theorem a4_prleeg {F : Finset Line} {L : Line} {M0 : Finset Line}
    (g : Space F) (hL : L ∈ F) (h5 : L.card = 5)
    (hM0F : M0 ⊆ Out F L) (hM0 : ∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N)
    (hdeg : Degen F L M0) (hPr : PrRule F L M0 = ∅) (hrest : ¬ A5 F L M0) :
    EFL13Completion.Colorable F := by
  classical
  have hM0L : ∀ M ∈ M0, Disjoint M L := fun M hM => (mem_filter.1 (hM0F hM)).2
  obtain ⟨c, cL, cM, cprop⟩ := kleur_hp hM0L hM0 hdeg
  -- kleur 0 ligt op elk anker (via L) en op elk punt van cov M0
  have hLHp : L ∈ Hp F L := mem_filter.2 ⟨hL, Or.inl rfl⟩
  have ov : ∀ e ∈ E F L, xc M0 e.2 ≤
      (colsP F L c ∅ (fun _ => 0) e.1 ∩ colsP F L c ∅ (fun _ => 0) e.2).card := by
    intro e he
    unfold xc
    split_ifs with hx
    · obtain ⟨M, hM, hxM⟩ := mem_biUnion.1 hx
      have hMF := (mem_filter.1 (hM0F hM)).1
      have hMHp : M ∈ Hp F L := by
        refine mem_filter.2 ⟨hMF, Or.inr ?_⟩
        rw [sdiff_eq_self_of_disjoint (hM0L M hM)]
        exact g.size M hMF
      have h0 : (0 : Fin 13) ∈ colsP F L c ∅ (fun _ => 0) e.1 ∩ colsP F L c ∅ (fun _ => 0) e.2 := by
        refine mem_inter.2 ⟨?_, ?_⟩
        · exact mem_union_left _ (mem_image.2 ⟨L, mem_thru.2 ⟨hLHp, (mem_E.1 he).1⟩, cL⟩)
        · exact mem_union_left _ (mem_image.2 ⟨M, mem_thru.2 ⟨hMHp, hxM⟩, cM M hM⟩)
      exact card_pos.2 ⟨0, h0⟩
    · exact Nat.zero_le _
  have hnot := not_or.1 hrest
  have h1 : ∀ e ∈ E F L, ¬ (7 + xc M0 e.2 < r F L e.1 + pa (PrRule F L M0) e.1 + o F L e.2 ∨
      4 + r F L e.1 + ex F L e.1 + xc M0 e.2 < d F L e.2 + qx (PrRule F L M0) e.2) := by
    intro e he h
    apply hnot.1
    exact ⟨e, mem_sdiff.2 ⟨he, by rw [hPr]; exact notMem_empty _⟩, h⟩
  rw [hPr] at h1
  have hpa : ∀ a, pa (∅ : Finset (P × P)) a = 0 := fun _ => rfl
  have hqx : ∀ x, qx (∅ : Finset (P × P)) x = 0 := fun _ => rfl
  refine assemble5 g hL h5 c ∅ (empty_subset _) (fun _ => 0) cprop (by simp) (by simp) ?_ ?_
  · intro e he
    have he' := (mem_sdiff.1 he).1
    have := h1 e he'
    have := ov e he'
    simp only [hpa, hqx, not_or, not_lt] at *
    omega
  · intro e he
    have he' := (mem_sdiff.1 he).1
    have := h1 e he'
    have := ov e he'
    simp only [hpa, hqx, not_or, not_lt] at *
    omega

/-! ## Degeneratie uit een eliminatievolgorde -/

/-- Conflict als Bool. -/
def confB (M N : Line) : Bool := decide (M ≠ N) && !decide (Disjoint M N)

/-- Elke lijn heeft minder dan 12 conflicten met zichzelf en de lijnen die volgen. -/
def fwB : List Line → Bool
  | [] => true
  | M :: rest => decide (((M :: rest).filter (confB M)).length < 12) && fwB rest

theorem conf_iff (M N : Line) : Conf M N ↔ confB M N = true := by
  simp [Conf, confB]

theorem degen_aux : ∀ (l : List Line), fwB l = true → ∀ S : Finset Line, (∀ N ∈ S, N ∈ l) → S.Nonempty →
    ∃ M ∈ S, (S.filter (Conf M)).card < 12
  | [], _, S, hS, hne => by
    obtain ⟨N, hN⟩ := hne
    exact absurd (hS N hN) (List.not_mem_nil)
  | M :: rest, h, S, hS, hne => by
    simp only [fwB, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hM : M ∈ S
    · refine ⟨M, hM, lt_of_le_of_lt ?_ h.1⟩
      calc (S.filter (Conf M)).card ≤ (((M :: rest).filter (confB M)).toFinset).card := by
            apply card_le_card
            intro N hN
            obtain ⟨hNS, hC⟩ := mem_filter.1 hN
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨hS N hNS, (conf_iff M N).1 hC⟩
        _ ≤ ((M :: rest).filter (confB M)).length := List.toFinset_card_le _
    · refine degen_aux rest h.2 S (fun N hN => ?_) hne
      rcases List.mem_cons.1 (hS N hN) with rfl | h'
      · exact absurd hN hM
      · exact h'

/-- Een eliminatievolgorde met voorwaartse graad < 12 die Hp \ (L ∪ M0) dekt, geeft `Degen`. -/
theorem degen_of_order {F : Finset Line} {L : Line} {M0 : Finset Line} (l : List Line)
    (hcov : ∀ M ∈ Hp F L \ insert L M0, M ∈ l) (hfw : fwB l = true) : Degen F L M0 :=
  fun S hS hne => degen_aux l hfw S (fun N hN => hcov N (hS hN)) hne

end EFLA5
