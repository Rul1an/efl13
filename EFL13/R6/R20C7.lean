module
public import EFL13.R6.Brug
@[expose] public section

/-!
# c7 ∩ buitenruimte 20: volledige deelcategorie met dekking na hernummering en kleuring

Claude Opus 5.5, 6 december 2026. Privé.

Domein: `LL.Space F`, een lijn `L ∈ F`, een hernummering σ met σ(L) = {0..5}, de buitenruimte
van σF is ruimte 20 uit `ruimten7.txt` in de vaste labeling (`OuterIs`), en de census-
voorwaarde c7 op σF: K ≥ 3, minstens twee kopiepunten, 37 ≤ m ≤ 54 (`census.c`, `cat[7]`).
De census vindt hier precies 4 configuraties (`telling/c7/c7-1-22.txt`); dat zijn de
representanten `rep0`–`rep3`, elk met een eigen 13-kleuring `cols0`–`cols3` (`gen.py`).
-/

namespace EFL13R6Brug
open Finset LL

def S20 : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 40, 48, 65, 66, 88, 100]

/-- Censusvoorwaarde c7 (`cat[7]` met het lijnbereik van `leaf`), op de gelabelde familie. -/
def C7 (G : Finset Line) : Prop :=
  3 ≤ EFL13C9Census.K G Lfix ∧ 2 ≤ (EFL13C9Census.copyPts G Lfix).card ∧
    37 ≤ G.card ∧ G.card ≤ 54

/-- Censusvoorwaarde c6 (`cat[6]`), voor de registratie. -/
def C6 (G : Finset Line) : Prop :=
  3 ≤ EFL13C9Census.K G Lfix ∧ (∃ x, EFL13C9Census.copyPts G Lfix = {x} ∧
    o G Lfix x = 5) ∧ 37 ≤ G.card ∧ G.card ≤ 54

instance (G : Finset Line) : Decidable (C7 G) := by unfold C7; infer_instance

def rep0 : List (Nat × Int) := [(3, -1), (5, -1), (6, -1), (9, -1), (10, -1), (12, 0), (17, -1), (18, -1), (20, 1), (33, -1), (34, -1), (40, 1), (48, 0), (65, -1), (66, -1), (88, -1), (100, -1)]

def cols0 : List (Nat × Nat) := [(63, 0), (192, 4), (320, 0), (384, 8), (576, 2), (640, 9), (769, 1), (1088, 3), (1152, 5), (1282, 2), (2112, 6), (2176, 0), (2562, 3), (3073, 4), (4160, 10), (4224, 7), (5632, 0), (6400, 5), (65, 8), (129, 10), (4097, 6), (66, 7), (130, 11), (4098, 1), (68, 5), (132, 2), (260, 3), (516, 6), (1028, 1), (2052, 7), (4100, 8), (72, 9), (136, 1), (264, 4), (520, 7), (1032, 6), (2056, 8), (4104, 2), (80, 11), (144, 3), (272, 6), (528, 5), (1040, 7), (2064, 1), (4112, 4), (96, 1), (160, 6), (288, 7), (544, 4), (1056, 8), (2080, 2), (4128, 3)]

def rep1 : List (Nat × Int) := [(3, -1), (5, -1), (6, -1), (9, -1), (10, -1), (12, 0), (17, -1), (18, -1), (20, 1), (33, -1), (34, -1), (40, 1), (48, 0), (65, -1), (66, -1), (88, -1), (100, 2)]

def cols1 : List (Nat × Nat) := [(63, 0), (192, 6), (320, 0), (384, 7), (576, 8), (640, 1), (769, 2), (1088, 7), (1152, 2), (1282, 3), (2112, 3), (2176, 0), (2562, 4), (3073, 5), (4160, 4), (4224, 9), (5632, 0), (6404, 1), (65, 10), (129, 8), (4097, 6), (66, 9), (130, 10), (4098, 5), (68, 11), (132, 5), (516, 6), (1028, 8), (72, 2), (136, 3), (264, 4), (520, 5), (1032, 1), (2056, 6), (4104, 7), (80, 1), (144, 4), (272, 5), (528, 3), (1040, 6), (2064, 7), (4112, 2), (96, 5), (160, 11), (288, 6), (544, 7), (1056, 4), (2080, 2), (4128, 3)]

def rep2 : List (Nat × Int) := [(3, -1), (5, -1), (6, -1), (9, -1), (10, -1), (12, 0), (17, -1), (18, -1), (20, 1), (33, -1), (34, -1), (40, 1), (48, 0), (65, -1), (66, -1), (88, 2), (100, -1)]

def cols2 : List (Nat × Nat) := [(63, 0), (192, 6), (320, 8), (384, 1), (576, 0), (640, 7), (769, 2), (1088, 4), (1152, 0), (1282, 3), (2112, 7), (2176, 2), (2562, 4), (3073, 5), (4160, 3), (4224, 9), (5636, 1), (6400, 0), (65, 10), (129, 8), (4097, 6), (66, 9), (130, 10), (4098, 5), (68, 11), (132, 5), (260, 6), (2052, 8), (72, 2), (136, 4), (264, 5), (520, 3), (1032, 6), (2056, 1), (4104, 7), (80, 1), (144, 3), (272, 4), (528, 5), (1040, 7), (2064, 6), (4112, 2), (96, 5), (160, 11), (288, 7), (544, 6), (1056, 2), (2080, 3), (4128, 4)]

def rep3 : List (Nat × Int) := [(3, -1), (5, -1), (6, -1), (9, -1), (10, -1), (12, 0), (17, -1), (18, -1), (20, 1), (33, -1), (34, -1), (40, 1), (48, 0), (65, -1), (66, -1), (88, 2), (100, 3)]

def cols3 : List (Nat × Nat) := [(63, 0), (192, 6), (320, 5), (384, 0), (576, 7), (640, 4), (769, 3), (1088, 8), (1152, 5), (1282, 4), (2112, 9), (2176, 3), (2562, 5), (3073, 6), (4160, 0), (4224, 7), (5636, 1), (6408, 2), (65, 2), (129, 1), (4097, 4), (66, 1), (130, 2), (4098, 3), (68, 11), (132, 10), (260, 6), (2052, 7), (72, 4), (136, 11), (520, 8), (1032, 3), (80, 3), (144, 9), (272, 7), (528, 6), (1040, 2), (2064, 1), (4112, 5), (96, 10), (160, 8), (288, 1), (544, 2), (1056, 7), (2080, 4), (4128, 6)]

def reps20 : List (List (Nat × Int)) := [rep0, rep1, rep2, rep3]

theorem S20_two : ∀ m ∈ S20, 2 ≤ (outerLine m).card := by decide +kernel

theorem reps_colorable : ∀ d ∈ reps20, EFL13Completion.Colorable (fam d) := by
  intro d hd
  simp only [reps20, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact fam_colorable rep0 cols0 (by decide +kernel) (by decide +kernel)
  · exact fam_colorable rep1 cols1 (by decide +kernel) (by decide +kernel)
  · exact fam_colorable rep2 cols2 (by decide +kernel) (by decide +kernel)
  · exact fam_colorable rep3 cols3 (by decide +kernel) (by decide +kernel)

/-- **c7 ∩ ruimte 20.** Dekking na hernummering en een kleuring, onder de expliciete
enumeratiehypothese van de census voor ruimte 20. -/
theorem r20c7 (henum : EnumHyp S20 C7 reps20) {F : Finset Line} {L : Line} (g : Space F)
    (hL : L ∈ F) (σ : Equiv.Perm (Fin 13)) (hσ : L.map σ.toEmbedding = Lfix)
    (hout : OuterIs (EFL13RankSixCatalogue.permFamily σ F) S20)
    (hc : C7 (EFL13RankSixCatalogue.permFamily σ F)) :
    ∃ d ∈ reps20, ∃ τ : Equiv.Perm (Fin 13),
      F = EFL13RankSixCatalogue.permFamily τ (fam d) ∧ EFL13Completion.Colorable F :=
  cover_colorable S20 C7 reps20 S20_two reps_colorable henum g hL σ hσ hout hc

/-! ## Werkelijke voorbeelden: de vier censusregels zelf -/

theorem space_of_rows (d : List (Nat × Int)) (rows : List (Nat × Nat))
    (hrows : rows.map Prod.fst = famMasks d)
    (hp : EFL13RankSixCatalogue.checksPairs rows = true)
    (hs : (famMasks d).all (fun m => decide (2 ≤ (line m).card)) = true) : Space (fam d) := by
  have e : fam d = EFL13RankSixCatalogue.family rows := by
    simp only [fam, EFL13RankSixCatalogue.family, ← hrows, List.map_map, Function.comp_def]
  obtain ⟨lin, cov⟩ := EFL13RankSixCatalogue.pairs_sound hp
  rw [← e] at lin cov
  refine ⟨?_, lin, cov⟩
  intro M hM
  simp only [fam, List.mem_toFinset, List.mem_map] at hM
  obtain ⟨m, hm, rfl⟩ := hM
  exact of_decide_eq_true (List.all_eq_true.mp hs m hm)

theorem cross_sdiff (a y : Nat) (ha : a < 6) (hy : y < 7) :
    (line (2 ^ a ||| 2 ^ (6 + y)) \ Lfix).card = 1 := by
  rw [card_eq_one]
  refine ⟨⟨6 + y, by omega⟩, ?_⟩
  ext z
  rw [mem_sdiff, mem_cross, mem_Lfix, mem_singleton]
  constructor
  · rintro ⟨h | h, hz⟩
    · omega
    · exact Fin.ext h
  · rintro rfl
    exact ⟨Or.inr rfl, by simp⟩

theorem outerIs_fam (d : List (Nat × Int)) (S : List Nat)
    (hd : d.all (fun e => decide (e.1 ∈ S ∧ e.2 < 6)) = true)
    (hS : S.all (fun m => d.any (fun e => e.1 == m)) = true) : OuterIs (fam d) S := by
  constructor
  · intro m hm
    obtain ⟨e, he, hem⟩ := List.any_eq_true.1 (List.all_eq_true.1 hS m hm)
    have hem' : e.1 = m := by simpa using hem
    have h6 : e.2 < 6 := (of_decide_eq_true (List.all_eq_true.1 hd e he)).2
    refine ⟨line (hpMask e), ?_, ?_⟩
    · simp only [fam, famMasks, List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_append]
      exact ⟨hpMask e, Or.inr (Or.inl ⟨e, he, rfl⟩), rfl⟩
    · rw [← hem']
      exact hp_sdiff e.1 e.2 h6
  · intro N hN two
    simp only [fam, famMasks, List.mem_toFinset, List.mem_map, List.mem_cons,
      List.mem_append] at hN
    obtain ⟨m, hm, rfl⟩ := hN
    rcases hm with rfl | ⟨e, he, rfl⟩ | hc
    · exfalso
      have : line 63 \ Lfix = ∅ := by simp [Lfix]
      rw [this] at two; simp at two
    · have hx := of_decide_eq_true (List.all_eq_true.1 hd e he)
      exact ⟨e.1, hx.1, hp_sdiff e.1 e.2 hx.2⟩
    · exfalso
      simp only [crossMasks, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter] at hc
      obtain ⟨a, ha, y, ⟨hy, -⟩, rfl⟩ := hc
      rw [cross_sdiff a y ha hy] at two
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Echte censusregel 0: alle domeinhypothesen gelden (identieke hernummering). -/
theorem real0 : Space (fam rep0) ∧ OuterIs (fam rep0) S20 ∧ C7 (fam rep0) :=
  ⟨space_of_rows rep0 cols0 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    outerIs_fam rep0 S20 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Echte censusregel 1: alle domeinhypothesen gelden (identieke hernummering). -/
theorem real1 : Space (fam rep1) ∧ OuterIs (fam rep1) S20 ∧ C7 (fam rep1) :=
  ⟨space_of_rows rep1 cols1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    outerIs_fam rep1 S20 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Echte censusregel 2: alle domeinhypothesen gelden (identieke hernummering). -/
theorem real2 : Space (fam rep2) ∧ OuterIs (fam rep2) S20 ∧ C7 (fam rep2) :=
  ⟨space_of_rows rep2 cols2 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    outerIs_fam rep2 S20 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Echte censusregel 3: alle domeinhypothesen gelden (identieke hernummering). -/
theorem real3 : Space (fam rep3) ∧ OuterIs (fam rep3) S20 ∧ C7 (fam rep3) :=
  ⟨space_of_rows rep3 cols3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    outerIs_fam rep3 S20 (by decide +kernel) (by decide +kernel), by decide +kernel⟩


/-- Beschadigde deelnemer: `rep0` met lijn 12 onverankerd (Out). Dan is K = 2 en valt de
configuratie buiten c7; de kernel bewijst dat. -/
def repBad : List (Nat × Int) :=
  rep0.map (fun e => if e.1 = 12 then (12, -1) else e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bad_participant : ¬ C7 (fam repBad) := by decide +kernel


end EFL13R6Brug
