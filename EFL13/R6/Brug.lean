module
public import EFL13.C9.C9Census
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Gedeelde Lean-brug voor de rang-6-censuscategorieën (c6, c7, …)

Claude Opus 5.5, 6 december 2026. Privé. Opdracht: `paper-dossier/OPDRACHT-C6-C7-AANSLUITING.md`.

Censuslabels: ankers 0–5 vormen `Lfix`, buitenpunt x is 6 + x. Een censusregel is een lijst
`d : List (Nat × Int)` van buitenmaskers met klasse (−1 = Out, c = anker c).

* `bridge`: in een lineaire ruimte `G` met `Lfix ∈ G` bepalen de lijnen met ≥ 2 buitenpunten
  de hele familie: `G = fam d`.
* `bridge_outer`: als de buitenprojecties van `G` precies de maskers `S` zijn, dan is
  `G = fam (S.map (m ↦ (m, clsOf G m)))`; de klassen worden uit `G` afgelezen.
* `cover_colorable`: dekking na hernummering plus kleuring, voor elke deelcategorie
  (buitenruimte `S`, censusvoorwaarde `P`, representanten `reps` met kleurgetuigen), onder de
  expliciete enumeratiehypothese `EnumHyp S P reps`.
-/

namespace EFL13R6Brug
open Finset LL

abbrev line := EFL13RankSixCatalogue.line

def anchorBit (c : Int) : Nat := if c < 0 then 0 else 2 ^ c.toNat
def hpMask (e : Nat × Int) : Nat := e.1 <<< 6 ||| anchorBit e.2
def coveredB (d : List (Nat × Int)) (a x : Nat) : Bool :=
  d.any (fun e => e.2 == (a : Int) && e.1.testBit x)
def crossMasks (d : List (Nat × Int)) : List Nat :=
  (List.range 6).flatMap (fun a =>
    ((List.range 7).filter (fun x => !coveredB d a x)).map (fun x => 2 ^ a ||| 2 ^ (6 + x)))
def famMasks (d : List (Nat × Int)) : List Nat := 63 :: (d.map hpMask ++ crossMasks d)
def fam (d : List (Nat × Int)) : Finset Line := ((famMasks d).map line).toFinset
def Lfix : Line := line 63
def outerLine (m : Nat) : Line := line (m <<< 6)

/-! ## Maskerlemma's -/

theorem mem_Lfix (x : Fin 13) : x ∈ Lfix ↔ x.val < 6 := by
  unfold Lfix
  rw [EFL13RankSixCatalogue.mem_line]
  fin_cases x <;> decide

theorem mem_outer (m : Nat) (x : Fin 13) :
    x ∈ outerLine m ↔ 6 ≤ x.val ∧ m.testBit (x.val - 6) = true := by
  unfold outerLine
  rw [EFL13RankSixCatalogue.mem_line, Nat.testBit_shiftLeft]
  simp

theorem mem_hp (m : Nat) (c : Int) (x : Fin 13) :
    x ∈ line (hpMask (m, c)) ↔
      (0 ≤ c ∧ x.val = c.toNat) ∨ (6 ≤ x.val ∧ m.testBit (x.val - 6) = true) := by
  rw [EFL13RankSixCatalogue.mem_line]
  unfold hpMask anchorBit
  by_cases hc : c < 0
  · simp only [hc, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit,
      Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨h, -⟩ | h)
      · omega
      · exact h
  · simp only [hc, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl ⟨by omega, h.symm⟩
    · rintro (⟨-, h⟩ | h)
      · exact Or.inr h.symm
      · exact Or.inl h

theorem mem_cross (a y : Nat) (x : Fin 13) :
    x ∈ line (2 ^ a ||| 2 ^ (6 + y)) ↔ x.val = a ∨ x.val = 6 + y := by
  rw [EFL13RankSixCatalogue.mem_line]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem hp_sdiff (m : Nat) (c : Int) (hc : c < 6) :
    line (hpMask (m, c)) \ Lfix = outerLine m := by
  ext x
  rw [mem_sdiff, mem_hp, mem_Lfix, mem_outer]
  constructor
  · rintro ⟨h | h, hx⟩
    · omega
    · exact h
  · intro h
    exact ⟨Or.inr h, by omega⟩

/-! ## Lineaire ruimten onder hernummering -/

theorem space_perm {F : Finset Line} (σ : Equiv.Perm (Fin 13)) (g : Space F) :
    Space (EFL13RankSixCatalogue.permFamily σ F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨N, hN, rfl⟩ := mem_image.1 hM
    rw [card_map]; exact g.size N hN
  · intro M hM M' hM' ne
    obtain ⟨N, hN, rfl⟩ := mem_image.1 hM
    obtain ⟨N', hN', rfl⟩ := mem_image.1 hM'
    rw [← map_inter, card_map]
    exact g.linear N hN N' hN' (fun e => ne (by rw [e]))
  · intro x y xy
    obtain ⟨N, hN, hx, hy⟩ := g.complete (σ.symm x) (σ.symm y) (σ.symm.injective.ne xy)
    exact ⟨N.map σ.toEmbedding, mem_image.2 ⟨N, hN, rfl⟩, mem_map.2 ⟨_, hx, by simp⟩,
      mem_map.2 ⟨_, hy, by simp⟩⟩

theorem permFamily_trans (p q : Equiv.Perm (Fin 13)) (F : Finset Line) :
    EFL13RankSixCatalogue.permFamily q (EFL13RankSixCatalogue.permFamily p F) =
      EFL13RankSixCatalogue.permFamily (p.trans q) F := by
  ext M
  simp only [EFL13RankSixCatalogue.permFamily, mem_image]
  constructor
  · rintro ⟨_, ⟨N, hN, rfl⟩, rfl⟩; exact ⟨N, hN, by rw [map_map]; rfl⟩
  · rintro ⟨N, hN, rfl⟩; exact ⟨_, ⟨N, hN, rfl⟩, by rw [map_map]; rfl⟩

theorem permFamily_symm (σ : Equiv.Perm (Fin 13)) (F : Finset Line) :
    EFL13RankSixCatalogue.permFamily σ.symm (EFL13RankSixCatalogue.permFamily σ F) = F := by
  rw [permFamily_trans]
  ext M
  simp [EFL13RankSixCatalogue.permFamily]

/-! ## De reconstructie -/

section Bridge
variable {G : Finset Line} (g : Space G) (hL : Lfix ∈ G)

include g hL in
theorem meet1 {N : Line} (hN : N ∈ G) (ne : N ≠ Lfix) : (N ∩ Lfix).card ≤ 1 :=
  meet_le g hL hN ne

include g hL in
/-- **Reconstructie.** De lijnen met ≥ 2 buitenpunten bepalen de familie. -/
theorem bridge (d : List (Nat × Int)) (hrange : ∀ e ∈ d, -1 ≤ e.2 ∧ e.2 < 6)
    (hmem : ∀ e ∈ d, line (hpMask e) ∈ G)
    (htwo : ∀ e ∈ d, 2 ≤ (line (hpMask e) \ Lfix).card)
    (hall : ∀ N ∈ G, 2 ≤ (N \ Lfix).card → ∃ e ∈ d, N = line (hpMask e)) :
    G = fam d := by
  ext N
  simp only [fam, famMasks, List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_append]
  constructor
  · intro hN
    by_cases eL : N = Lfix
    · exact ⟨63, Or.inl rfl, eL.symm⟩
    by_cases two : 2 ≤ (N \ Lfix).card
    · obtain ⟨e, he, rfl⟩ := hall N hN two
      exact ⟨hpMask e, Or.inr (Or.inl ⟨e, he, rfl⟩), rfl⟩
    -- een kruispaar {a, x}
    have m1 := meet1 g hL hN eL
    have sz := g.size N hN
    have split := card_sdiff_add_card_inter N Lfix
    have c1 : (N \ Lfix).card = 1 := by omega
    have c2 : (N ∩ Lfix).card = 1 := by omega
    obtain ⟨x, hx⟩ := card_eq_one.1 c1
    obtain ⟨a, ha⟩ := card_eq_one.1 c2
    have hxN : x ∈ N := (mem_sdiff.1 (hx ▸ mem_singleton_self x)).1
    have hxL : x ∉ Lfix := (mem_sdiff.1 (hx ▸ mem_singleton_self x)).2
    have haN : a ∈ N := (mem_inter.1 (ha ▸ mem_singleton_self a)).1
    have haL : a ∈ Lfix := (mem_inter.1 (ha ▸ mem_singleton_self a)).2
    rw [mem_Lfix] at haL hxL
    have hNeq : N = {a, x} := by
      ext z
      constructor
      · intro hz
        by_cases hzL : z ∈ Lfix
        · have : z ∈ N ∩ Lfix := mem_inter.2 ⟨hz, hzL⟩
          rw [ha] at this; rw [mem_singleton.1 this]; simp
        · have : z ∈ N \ Lfix := mem_sdiff.2 ⟨hz, hzL⟩
          rw [hx] at this; rw [mem_singleton.1 this]; simp
      · intro hz
        rcases mem_insert.1 hz with rfl | hz
        · exact haN
        · rw [mem_singleton.1 hz]; exact hxN
    have ncov : coveredB d a.val (x.val - 6) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      obtain ⟨e, he, hb⟩ := List.any_eq_true.1 hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨hea, hbit⟩ := hb
      have aE : a ∈ line (hpMask e) := by
        have := (mem_hp e.1 e.2 a).2 (Or.inl ⟨by omega, by omega⟩)
        simpa using this
      have xE : x ∈ line (hpMask e) := by
        have := (mem_hp e.1 e.2 x).2 (Or.inr ⟨by omega, hbit⟩)
        simpa using this
      have ax : a ≠ x := fun h => by rw [h] at haL; omega
      have eq := g.eq hN (hmem e he) ax haN hxN aE xE
      have t := htwo e he
      rw [← eq] at t
      exact two t
    refine ⟨2 ^ a.val ||| 2 ^ (6 + (x.val - 6)), Or.inr (Or.inr ?_), ?_⟩
    · simp only [crossMasks, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
      exact ⟨a.val, haL, x.val - 6, ⟨by omega, by simp [ncov]⟩, rfl⟩
    · rw [hNeq]
      ext z
      rw [mem_cross]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by omega))
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by omega)
  · rintro ⟨m, hm, rfl⟩
    rcases hm with rfl | ⟨e, he, rfl⟩ | hc
    · exact hL
    · exact hmem e he
    · simp only [crossMasks, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter] at hc
      obtain ⟨a, ha6, y, ⟨hy7, hcov⟩, rfl⟩ := hc
      simp only [Bool.not_eq_true'] at hcov
      let pa : Fin 13 := ⟨a, by omega⟩
      let px : Fin 13 := ⟨6 + y, by omega⟩
      have apx : pa ≠ px := fun h => by
        have := congrArg Fin.val h; simp [pa, px] at this; omega
      obtain ⟨N, hN, haN, hxN⟩ := g.complete pa px apx
      have pxL : px ∉ Lfix := by rw [mem_Lfix]; simp [px]
      have paL : pa ∈ Lfix := by rw [mem_Lfix]; simp [pa]; omega
      have neL : N ≠ Lfix := fun e => pxL (e ▸ hxN)
      by_cases two : 2 ≤ (N \ Lfix).card
      · exfalso
        obtain ⟨e, he, rfl⟩ := hall N hN two
        have r := hrange e he
        rcases (mem_hp e.1 e.2 pa).1 (by simpa using haN) with ⟨h0, hea⟩ | ⟨h6, -⟩
        · rcases (mem_hp e.1 e.2 px).1 (by simpa using hxN) with ⟨-, hex⟩ | ⟨-, hb⟩
          · simp [px] at hex; omega
          · have : coveredB d a y = true := by
              apply List.any_eq_true.2
              refine ⟨e, he, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq]
              refine ⟨by simp [pa] at hea; omega, by simpa [px] using hb⟩
            rw [this] at hcov; exact Bool.noConfusion hcov
        · simp [pa] at h6; omega
      · have m1 := meet1 g hL hN neL
        have split := card_sdiff_add_card_inter N Lfix
        have sub : ({pa, px} : Line) ⊆ N := by
          intro z hz
          rcases mem_insert.1 hz with rfl | hz
          · exact haN
          · rw [mem_singleton.1 hz]; exact hxN
        have eq := eq_of_subset_of_card_le sub (by rw [card_pair apx]; omega)
        have lineq : line (2 ^ a ||| 2 ^ (6 + y)) = {pa, px} := by
          ext z
          rw [mem_cross]
          simp only [mem_insert, mem_singleton]
          constructor
          · rintro (h | h)
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
        rw [lineq, eq]
        exact hN

/-! ## Klassen aflezen uit de buitenprojecties -/

open Classical in
/-- De lijn van `G` met buitenprojectie `outerLine m` (indien aanwezig). -/
noncomputable def lineOf (G : Finset Line) (m : Nat) : Line :=
  if h : ∃ N ∈ G, N \ Lfix = outerLine m then h.choose else ∅

open Classical in
/-- Het anker van die lijn, of −1 als ze onverankerd is. -/
noncomputable def clsOf (G : Finset Line) (m : Nat) : Int :=
  if h : (lineOf G m ∩ Lfix).Nonempty then (h.choose.val : Int) else -1

theorem lineOf_spec {G : Finset Line} {m : Nat} (h : ∃ N ∈ G, N \ Lfix = outerLine m) :
    lineOf G m ∈ G ∧ lineOf G m \ Lfix = outerLine m := by
  unfold lineOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

include g hL in
theorem line_cls {m : Nat} (h : ∃ N ∈ G, N \ Lfix = outerLine m)
    (h2 : 2 ≤ (outerLine m).card) :
    line (hpMask (m, clsOf G m)) = lineOf G m ∧ -1 ≤ clsOf G m ∧ clsOf G m < 6 := by
  obtain ⟨hN, hproj⟩ := lineOf_spec h
  set N := lineOf G m with hNdef
  have neL : N ≠ Lfix := by
    intro e
    rw [e, sdiff_self] at hproj
    rw [← hproj] at h2
    simp at h2
  have m1 := meet1 g hL hN neL
  unfold clsOf
  rw [← hNdef]
  by_cases hne : (N ∩ Lfix).Nonempty
  · simp only [hne, ↓reduceDIte]
    set a := hne.choose with ha
    have haNL : a ∈ N ∩ Lfix := hne.choose_spec
    have haL : a.val < 6 := (mem_Lfix a).1 (mem_inter.1 haNL).2
    refine ⟨?_, by omega, by omega⟩
    ext x
    rw [mem_hp]
    constructor
    · rintro (⟨-, hx⟩ | ⟨h6, hb⟩)
      · have : x = a := Fin.ext (by simpa using hx)
        rw [this]; exact (mem_inter.1 haNL).1
      · have : x ∈ outerLine m := (mem_outer m x).2 ⟨h6, hb⟩
        rw [← hproj] at this; exact (mem_sdiff.1 this).1
    · intro hx
      by_cases hxL : x ∈ Lfix
      · left
        have := card_le_one.1 m1 x (mem_inter.2 ⟨hx, hxL⟩) a haNL
        rw [this]; simp
      · right
        have : x ∈ N \ Lfix := mem_sdiff.2 ⟨hx, hxL⟩
        rw [hproj] at this; exact (mem_outer m x).1 this
  · simp only [hne, ↓reduceDIte]
    refine ⟨?_, by omega, by omega⟩
    ext x
    rw [mem_hp]
    constructor
    · rintro (⟨h0, -⟩ | ⟨h6, hb⟩)
      · omega
      · have : x ∈ outerLine m := (mem_outer m x).2 ⟨h6, hb⟩
        rw [← hproj] at this; exact (mem_sdiff.1 this).1
    · intro hx
      by_cases hxL : x ∈ Lfix
      · exact absurd ⟨x, mem_inter.2 ⟨hx, hxL⟩⟩ hne
      · right
        have : x ∈ N \ Lfix := mem_sdiff.2 ⟨hx, hxL⟩
        rw [hproj] at this; exact (mem_outer m x).1 this

include g hL in
/-- **Reconstructie uit de buitenruimte.** -/
theorem bridge_outer (S : List Nat)
    (hS1 : ∀ m ∈ S, ∃ N ∈ G, N \ Lfix = outerLine m)
    (hS2 : ∀ N ∈ G, 2 ≤ (N \ Lfix).card → ∃ m ∈ S, N \ Lfix = outerLine m)
    (hS3 : ∀ m ∈ S, 2 ≤ (outerLine m).card) :
    G = fam (S.map (fun m => (m, clsOf G m))) ∧ ∀ m ∈ S, -1 ≤ clsOf G m ∧ clsOf G m < 6 := by
  have lc (m : Nat) (hm : m ∈ S) := line_cls g hL (hS1 m hm) (hS3 m hm)
  refine ⟨bridge g hL _ ?_ ?_ ?_ ?_, fun m hm => (lc m hm).2⟩
  · intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    exact (lc m hm).2
  · intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    rw [(lc m hm).1]; exact (lineOf_spec (hS1 m hm)).1
  · intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    rw [(lc m hm).1, (lineOf_spec (hS1 m hm)).2]; exact hS3 m hm
  · intro N hN two
    obtain ⟨m, hm, hproj⟩ := hS2 N hN two
    refine ⟨(m, clsOf G m), List.mem_map.2 ⟨m, hm, rfl⟩, ?_⟩
    rw [(lc m hm).1]
    obtain ⟨hN', hproj'⟩ := lineOf_spec (hS1 m hm)
    -- twee lijnen met dezelfde buitenprojectie (≥ 2 punten) zijn gelijk
    have h2 := hS3 m hm
    rw [← hproj] at h2
    obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.1 (by omega : 1 < (N \ Lfix).card)
    have hy' : y ∈ lineOf G m \ Lfix := by rw [hproj', ← hproj]; exact hy
    have hz' : z ∈ lineOf G m \ Lfix := by rw [hproj', ← hproj]; exact hz
    exact g.eq hN hN' yz (mem_sdiff.1 hy).1 (mem_sdiff.1 hz).1 (mem_sdiff.1 hy').1
      (mem_sdiff.1 hz').1

end Bridge

/-! ## Dekking na hernummering en kleuring -/

/-- De expliciete enumeratiehypothese van een deelcategorie: elke klassentoewijzing op de
buitenruimte `S` die een lineaire ruimte geeft en aan `P` voldoet, is op hernummering van de
ankers na een van de representanten. Dit is wat de census voor `S` heeft opgesomd. -/
def EnumHyp (S : List Nat) (P : Finset Line → Prop) (reps : List (List (Nat × Int))) : Prop :=
  ∀ f : Nat → Int, (∀ m ∈ S, -1 ≤ f m ∧ f m < 6) →
    Space (fam (S.map (fun m => (m, f m)))) → P (fam (S.map (fun m => (m, f m)))) →
    ∃ d ∈ reps, ∃ π : Equiv.Perm (Fin 13), (∀ x : Fin 13, 6 ≤ x.val → π x = x) ∧
      fam (S.map (fun m => (m, f m))) = EFL13RankSixCatalogue.permFamily π (fam d)

/-- De buitenruimte van de hernummerde familie is `S`. -/
def OuterIs (G : Finset Line) (S : List Nat) : Prop :=
  (∀ m ∈ S, ∃ N ∈ G, N \ Lfix = outerLine m) ∧
  (∀ N ∈ G, 2 ≤ (N \ Lfix).card → ∃ m ∈ S, N \ Lfix = outerLine m)

/-- **Gedeelde brug.** Dekking na hernummering en een kleuring, voor elke deelcategorie met
kleurgetuigen voor de representanten, onder de enumeratiehypothese. -/
theorem cover_colorable (S : List Nat) (P : Finset Line → Prop) (reps : List (List (Nat × Int)))
    (hS3 : ∀ m ∈ S, 2 ≤ (outerLine m).card)
    (hreps : ∀ d ∈ reps, EFL13Completion.Colorable (fam d))
    (henum : EnumHyp S P reps)
    {F : Finset Line} {L : Line} (g : Space F) (hL : L ∈ F) (σ : Equiv.Perm (Fin 13))
    (hσ : L.map σ.toEmbedding = Lfix)
    (hout : OuterIs (EFL13RankSixCatalogue.permFamily σ F) S)
    (hP : P (EFL13RankSixCatalogue.permFamily σ F)) :
    ∃ d ∈ reps, ∃ τ : Equiv.Perm (Fin 13),
      F = EFL13RankSixCatalogue.permFamily τ (fam d) ∧ EFL13Completion.Colorable F := by
  set G := EFL13RankSixCatalogue.permFamily σ F with hG
  have gG : Space G := space_perm σ g
  have hLG : Lfix ∈ G := mem_image.2 ⟨L, hL, hσ⟩
  obtain ⟨eq, range⟩ := bridge_outer gG hLG S hout.1 hout.2 hS3
  obtain ⟨d, hd, π, -, hπ⟩ := henum (clsOf G) range (eq ▸ gG) (eq ▸ hP)
  have hGd : G = EFL13RankSixCatalogue.permFamily π (fam d) := eq.trans hπ
  refine ⟨d, hd, π.trans σ.symm, ?_, ?_⟩
  · rw [← permFamily_trans, ← hGd, hG, permFamily_symm]
  · apply EFL13RankSixCatalogue.colorable_of_permFamily σ
    rw [← hG, hGd]
    exact EFL13RankSixCatalogue.colorable_permFamily π (hreps d hd)

/-- Een kleurgetuige op maskerniveau geeft een kleuring van `fam d`. -/
theorem fam_colorable (d : List (Nat × Int)) (rows : List (Nat × Nat))
    (hrows : rows.map Prod.fst = famMasks d)
    (hc : EFL13RankSixCatalogue.checksColors rows = true) :
    EFL13Completion.Colorable (fam d) := by
  have e : fam d = EFL13RankSixCatalogue.family rows := by
    simp only [fam, EFL13RankSixCatalogue.family, ← hrows, List.map_map, Function.comp_def]
  rw [e]
  exact EFL13RankSixCatalogue.colors_sound hc


end EFL13R6Brug
