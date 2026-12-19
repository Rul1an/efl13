module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-!
# Het profiel m = 20, t = 12, q = 5, f = 1 is leeg (tweekantenargument)

Claude Opus 5.5, 6 december 2026. Privé. Zie `../RESULTAAT.md` §8.

Een lineaire ruimte `Q` op `Fin 13` (lijnen van minstens twee punten, elk puntpaar gedekt) heeft een
*skelet*: de lijnen van minstens vier punten. Het restgraaf `R` bestaat uit de paren die door geen
skeletlijn gedekt worden. In het profiel staan precies twee paarlijnen; elke andere restkant ligt
in een triple.

*Tweekantenargument.* Laat `e1, e2` de twee paarlijnen zijn. Per punt geldt
`Σ_{L ∋ x} (|L| - 1) = 12`, dus het aantal paarlijnen door `x` heeft dezelfde pariteit als het
aantal quads door `x` (`pariteit`). Verder ligt elke restkant buiten `{e1, e2}` in een driehoek van
`R - {e1, e2}` (`driehoek`). De Bool-toets `obstr K` zegt dat geen keuze van twee restkanten aan
beide eisen voldoet. `geen_ruimte` maakt daaruit: geen `Q` met skelet `K`. Voor de 28
vertegenwoordigers van type (1,5) wordt `obstr` met `decide` nagegaan, en `geen_ruimte_perm`
brengt het over op elk skelet dat er een puntpermutatie van is.
-/

namespace EFLLeeg15
open Finset

abbrev P := Fin 13
abbrev Line := Finset P

/-! ## Ruimten -/

/-- Lineaire ruimte op 13 punten met precies twee paarlijnen. -/
structure Ruimte (Q : Finset Line) : Prop where
  size : ∀ L ∈ Q, 2 ≤ L.card
  linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1
  cover : ∀ x y : P, x ≠ y → ∃ L ∈ Q, x ∈ L ∧ y ∈ L
  twee : (Q.filter (fun L => L.card = 2)).card = 2

variable {Q : Finset Line}

/-- Twee punten liggen op hoogstens één lijn. -/
theorem uniek (h : Ruimte Q) {L M : Line} (hL : L ∈ Q) (hM : M ∈ Q) {x y : P} (hxy : x ≠ y)
    (hxL : x ∈ L) (hyL : y ∈ L) (hxM : x ∈ M) (hyM : y ∈ M) : L = M := by
  by_contra hne
  have := h.linear L hL M hM hne
  have hsub : ({x, y} : Finset P) ⊆ L ∩ M := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨hxL, hxM⟩
    · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hyL, hyM⟩
  have := card_le_card hsub
  rw [card_pair hxy] at this
  omega

/-- Puntgraad: de lijnen door `x` verdelen de twaalf andere punten. -/
theorem graad (h : Ruimte Q) (x : P) :
    ∑ L ∈ Q.filter (fun L => x ∈ L), (L.card - 1) = 12 := by
  have hU : (Q.filter (fun L => x ∈ L)).biUnion (fun L => L.erase x) = univ.erase x := by
    ext y
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨L, ⟨_, _⟩, hyx, _⟩
      exact hyx
    · intro hyx
      obtain ⟨L, hL, hx, hy⟩ := h.cover x y (Ne.symm hyx)
      exact ⟨L, ⟨hL, hx⟩, hyx, hy⟩
  have hD : ((Q.filter (fun L => x ∈ L)) : Set Line).PairwiseDisjoint (fun L => L.erase x) := by
    intro L hL M hM hne
    simp only [coe_filter, Set.mem_ofPred_eq] at hL hM
    rw [Function.onFun, disjoint_left]
    intro y hyL hyM
    rw [mem_erase] at hyL hyM
    exact hne (uniek h hL.1 hM.1 (Ne.symm hyL.1) hL.2 hyL.2 hM.2 hyM.2)
  have hc := card_biUnion hD
  rw [hU, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hc
  have hs : ∑ L ∈ Q.filter (fun L => x ∈ L), (L.card - 1) =
      ∑ L ∈ Q.filter (fun L => x ∈ L), (L.erase x).card := by
    refine sum_congr rfl ?_
    intro L hL
    rw [mem_filter] at hL
    rw [card_erase_of_mem hL.2]
  rw [hs, ← hc]

/-- Pariteit: het aantal paarlijnen plus het aantal quads door `x` is even (alle lijnen hebben
hoogstens vijf punten). -/
theorem pariteit (h : Ruimte Q) (le5 : ∀ L ∈ Q, L.card ≤ 5) (x : P) :
    ((Q.filter (fun L => x ∈ L ∧ L.card = 2)).card +
      (Q.filter (fun L => x ∈ L ∧ L.card = 4)).card) % 2 = 0 := by
  have hg := graad h x
  have key : ∀ L ∈ Q.filter (fun L => x ∈ L),
      (L.card - 1) % 2 = ((if L.card = 2 then 1 else 0) + (if L.card = 4 then 1 else 0)) % 2 := by
    intro L hL
    rw [mem_filter] at hL
    have h2 := h.size L hL.1
    have h5 := le5 L hL.1
    interval_cases L.card <;> simp
  have hmod : (∑ L ∈ Q.filter (fun L => x ∈ L), (L.card - 1)) % 2 =
      (∑ L ∈ Q.filter (fun L => x ∈ L),
        ((if L.card = 2 then 1 else 0) + (if L.card = 4 then 1 else 0))) % 2 := by
    rw [sum_nat_mod, sum_congr rfl key, ← sum_nat_mod]
  have e : ∑ L ∈ Q.filter (fun L => x ∈ L),
      ((if L.card = 2 then 1 else 0) + (if L.card = 4 then 1 else 0)) =
      (Q.filter (fun L => x ∈ L ∧ L.card = 2)).card +
        (Q.filter (fun L => x ∈ L ∧ L.card = 4)).card := by
    rw [sum_add_distrib, sum_boole, sum_boole, filter_filter, filter_filter, Nat.cast_id, Nat.cast_id]
  rw [hg, e] at hmod
  omega

/-! ## Skeletten als bitmaskers -/

/-- De lijn van een bitmasker. -/
def ofMask (m : Nat) : Line := univ.filter (fun x : P => m.testBit x.val)

/-- Het skelet van een lijst bitmaskers. -/
def sk (K : List Nat) : Finset Line := (K.map ofMask).toFinset

/-- Restkant in Bool-vorm: verschillende punten die geen masker samen bevat. -/
def Rb (K : List Nat) (u v : Nat) : Bool :=
  u != v && !(K.any fun m => m.testBit u && m.testBit v)

/-- Aantal punten van een masker binnen `0..12`. -/
def popc (m : Nat) : Nat := ((List.range 13).filter fun i => m.testBit i).length

/-- `x` ligt op een oneven aantal quads (maskers met vier punten). -/
def oddQ (K : List Nat) (x : Nat) : Bool :=
  (K.filter fun m => m.testBit x && popc m == 4).length % 2 == 1

def inE (a b c d u v : Nat) : Bool :=
  (u == a && v == b) || (u == b && v == a) || (u == c && v == d) || (u == d && v == c)

/-- De restkant `uv` ligt in een driehoek van `R - {ab, cd}`. -/
def triOK (K : List Nat) (a b c d u v : Nat) : Bool :=
  (List.range 13).any fun w =>
    Rb K u w && Rb K v w && !inE a b c d u w && !inE a b c d v w

/-- De keuze `{ab, cd}` voor de twee paarlijnen faalt: pariteit klopt niet, of een andere restkant
ligt in geen driehoek. -/
def caseFails (K : List Nat) (a b c d : Nat) : Bool :=
  !((List.range 13).all fun x => oddQ K x == (((x == a) || (x == b)) != ((x == c) || (x == d)))) ||
  (List.range 13).any fun u => (List.range 13).any fun v =>
    Rb K u v && !inE a b c d u v && !triOK K a b c d u v

/-- Tweekantenobstructie: elke keuze van twee verschillende restkanten faalt. -/
def obstr (K : List Nat) : Bool :=
  (List.range 13).all fun a => (List.range 13).all fun b =>
  (List.range 13).all fun c => (List.range 13).all fun d =>
    !(Rb K a b && Rb K c d && decide (a < b) && decide (c < d) && !(a == c && b == d)) ||
      caseFails K a b c d

/-! ## Brug tussen skelet en ruimte -/

theorem mem_ofMask {m : Nat} {x : P} : x ∈ ofMask m ↔ m.testBit x.val = true := by
  simp [ofMask]

theorem mem_sk {K : List Nat} {L : Line} : L ∈ sk K ↔ ∃ m ∈ K, ofMask m = L := by
  simp [sk]

/-- Een paar met twee punten, geordend. -/
theorem pair_ordered {L : Line} (h : L.card = 2) : ∃ a b : P, a < b ∧ L = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hxy with hl | hl
  · exact ⟨x, y, hl, rfl⟩
  · exact ⟨y, x, hl, pair_comm x y⟩

section Sound
variable {K : List Nat}

/-- Een masker bevat `u` en `v` precies als een lange lijn van `Q` dat doet. -/
theorem cov_iff (hsk : Q.filter (fun L => 4 ≤ L.card) = sk K) (u v : P) :
    (K.any fun m => m.testBit u.val && m.testBit v.val) = true ↔
      ∃ L ∈ Q, 4 ≤ L.card ∧ u ∈ L ∧ v ∈ L := by
  constructor
  · intro hk
    obtain ⟨m, hm, hb⟩ := List.any_eq_true.mp hk
    rw [Bool.and_eq_true] at hb
    have hL : ofMask m ∈ Q.filter (fun L => 4 ≤ L.card) := by
      rw [hsk, mem_sk]; exact ⟨m, hm, rfl⟩
    rw [mem_filter] at hL
    exact ⟨ofMask m, hL.1, hL.2, mem_ofMask.mpr hb.1, mem_ofMask.mpr hb.2⟩
  · rintro ⟨L, hL, h4, hu, hv⟩
    have hL' : L ∈ sk K := by rw [← hsk, mem_filter]; exact ⟨hL, h4⟩
    obtain ⟨m, hm, rfl⟩ := mem_sk.mp hL'
    exact List.any_eq_true.mpr ⟨m, hm, by rw [Bool.and_eq_true]; exact ⟨mem_ofMask.mp hu, mem_ofMask.mp hv⟩⟩

/-- Een lijn met hoogstens drie punten levert een restkant. -/
theorem Rb_of_line (h : Ruimte Q) (hsk : Q.filter (fun L => 4 ≤ L.card) = sk K) {L : Line} (hL : L ∈ Q) (h3 : L.card ≤ 3) {u v : P} (huv : u ≠ v)
    (hu : u ∈ L) (hv : v ∈ L) : Rb K u.val v.val = true := by
  unfold Rb
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  refine ⟨fun e => huv (Fin.ext e), ?_⟩
  by_contra hk
  rw [Bool.not_eq_false] at hk
  obtain ⟨M, hM, h4, huM, hvM⟩ := (cov_iff hsk u v).mp hk
  have := uniek h hL hM huv hu hv huM hvM
  subst this
  omega

/-- Een restkant ligt op een lijn met hoogstens drie punten. -/
theorem line_of_Rb (h : Ruimte Q) (hsk : Q.filter (fun L => 4 ≤ L.card) = sk K) {u v : P} (hR : Rb K u.val v.val = true) :
    u ≠ v ∧ ∃ L ∈ Q, L.card ≤ 3 ∧ u ∈ L ∧ v ∈ L := by
  unfold Rb at hR
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hR
  have huv : u ≠ v := fun e => hR.1 (congrArg Fin.val e)
  obtain ⟨L, hL, hu, hv⟩ := h.cover u v huv
  refine ⟨huv, L, hL, ?_, hu, hv⟩
  by_contra h4
  have hk := (cov_iff hsk u v).mpr ⟨L, hL, by omega, hu, hv⟩
  rw [hR.2] at hk
  exact Bool.false_ne_true hk

end Sound

theorem inE_iff {a b c d u v : Nat} :
    inE a b c d u v = true ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = c ∧ v = d) ∨ (u = d ∧ v = c) := by
  simp [inE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Gelijke paren: de punten komen overeen, eventueel verwisseld. -/
theorem pair_cases {p q u v : P} (h : ({p, q} : Line) = {u, v}) (huv : u ≠ v) :
    (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  have hu : u ∈ ({p, q} : Line) := by rw [h]; simp
  have hv : v ∈ ({p, q} : Line) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

/-- Een lijn met twee punten is het paar van die punten. -/
theorem eq_pair_of_card {L : Line} (h2 : L.card = 2) {u v : P} (huv : u ≠ v) (hu : u ∈ L) (hv : v ∈ L) :
    L = {u, v} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hu
    · rw [mem_singleton.mp hz]; exact hv
  · rw [h2, card_pair huv]

/-- **Tweekantenargument.** Geldt de toets `obstr` voor `K`, dan bestaat geen lineaire ruimte op
13 punten met lijnen van hoogstens vijf punten, precies twee paarlijnen en skelet `K`. -/
theorem geen_ruimte (K : List Nat) (hob : obstr K = true)
    (hpop : ∀ m ∈ K, (ofMask m).card = popc m) (hnd : (K.map ofMask).Nodup)
    (h : Ruimte Q) (le5 : ∀ L ∈ Q, L.card ≤ 5)
    (hsk : Q.filter (fun L => 4 ≤ L.card) = sk K) : False := by
  -- de twee paarlijnen
  obtain ⟨e1, e2, hne, hE⟩ := card_eq_two.mp h.twee
  have mem2 : ∀ {L}, L ∈ Q.filter (fun L => L.card = 2) ↔ L ∈ Q ∧ L.card = 2 := by
    intro L; rw [mem_filter]
  have he1 : e1 ∈ Q ∧ e1.card = 2 := mem2.mp (by rw [hE]; simp)
  have he2 : e2 ∈ Q ∧ e2.card = 2 := mem2.mp (by rw [hE]; simp)
  obtain ⟨a, b, hab, rfl⟩ := pair_ordered he1.2
  obtain ⟨c, d, hcd, rfl⟩ := pair_ordered he2.2
  have hab' : a ≠ b := ne_of_lt hab
  have hcd' : c ≠ d := ne_of_lt hcd
  have Rab : Rb K a.val b.val = true :=
    Rb_of_line h hsk he1.1 (by rw [he1.2]; omega) hab' (by simp) (by simp)
  have Rcd : Rb K c.val d.val = true :=
    Rb_of_line h hsk he2.1 (by rw [he2.2]; omega) hcd' (by simp) (by simp)
  have hdiff : ¬ (a.val = c.val ∧ b.val = d.val) := by
    rintro ⟨h1, h2⟩
    exact hne (by rw [Fin.ext h1, Fin.ext h2])
  -- de toets voor deze keuze
  have hcase : caseFails K a.val b.val c.val d.val = true := by
    unfold obstr at hob
    simp only [List.all_eq_true, List.mem_range] at hob
    have := hob a.val a.isLt b.val b.isLt c.val c.isLt d.val d.isLt
    rw [Bool.or_eq_true] at this
    rcases this with h1 | h1
    · exfalso
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Rab, Rcd, decide_eq_false_iff_not] at h1
      rcases h1 with (((h1 | h1) | h1) | h1) | h1
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact h1 (Fin.lt_def.mp hab)
      · exact h1 (Fin.lt_def.mp hcd)
      · exact hdiff (by simpa using h1)
    · exact h1
  unfold caseFails at hcase
  rw [Bool.or_eq_true] at hcase
  rcases hcase with hpar | htri
  · -- pariteit faalt bij een punt x
    rw [Bool.not_eq_true', List.all_eq_false] at hpar
    obtain ⟨x, hx, hbad⟩ := hpar
    rw [List.mem_range] at hx
    set X : P := ⟨x, hx⟩ with hX
    have hp := pariteit h le5 X
    -- paarlijnen door X
    have hpairs : (Q.filter (fun L => X ∈ L ∧ L.card = 2)).card =
        (if X ∈ ({a, b} : Line) then 1 else 0) + (if X ∈ ({c, d} : Line) then 1 else 0) := by
      have e : Q.filter (fun L => X ∈ L ∧ L.card = 2) =
          (Q.filter (fun L => L.card = 2)).filter (fun L => X ∈ L) := by
        rw [filter_filter]; congr 1; ext L; exact and_comm
      rw [e, hE, filter_insert, filter_singleton]
      by_cases h1 : X ∈ ({a, b} : Line) <;> by_cases h2 : X ∈ ({c, d} : Line) <;>
        simp [h1, h2, hne]
    -- quads door X
    have hquads : (Q.filter (fun L => X ∈ L ∧ L.card = 4)).card =
        (K.filter fun m => m.testBit x && popc m == 4).length := by
      have e : Q.filter (fun L => X ∈ L ∧ L.card = 4) =
          ((K.filter fun m => m.testBit x && popc m == 4).map ofMask).toFinset := by
        ext L
        simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq]
        constructor
        · rintro ⟨hL, hxL, h4⟩
          have hL' : L ∈ sk K := by rw [← hsk, mem_filter]; exact ⟨hL, by omega⟩
          obtain ⟨m, hm, rfl⟩ := mem_sk.mp hL'
          exact ⟨m, ⟨hm, mem_ofMask.mp hxL, by rw [← hpop m hm]; exact h4⟩, rfl⟩
        · rintro ⟨m, ⟨hm, hxm, h4⟩, rfl⟩
          have hin : ofMask m ∈ Q.filter (fun L => 4 ≤ L.card) := by rw [hsk, mem_sk]; exact ⟨m, hm, rfl⟩
          rw [mem_filter] at hin
          exact ⟨hin.1, mem_ofMask.mpr hxm, by rw [hpop m hm]; exact h4⟩
      rw [e, List.toFinset_card_of_nodup, List.length_map]
      exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
    rw [hpairs, hquads] at hp
    -- tegenspraak met de Bool-uitspraak
    have hmemab : X ∈ ({a, b} : Line) ↔ (x = a.val ∨ x = b.val) := by
      simp only [mem_insert, mem_singleton, hX, Fin.ext_iff]
    have hmemcd : X ∈ ({c, d} : Line) ↔ (x = c.val ∨ x = d.val) := by
      simp only [mem_insert, mem_singleton, hX, Fin.ext_iff]
    unfold oddQ at hbad
    set n := (K.filter fun m => m.testBit x && popc m == 4).length
    by_cases h1 : X ∈ ({a, b} : Line) <;> by_cases h2 : X ∈ ({c, d} : Line)
    all_goals
      have h1' := h1; have h2' := h2
      rw [hmemab] at h1'; rw [hmemcd] at h2'
      simp only [h1, h2, ↓reduceIte] at hp
      have hb1 : ((x == a.val) || (x == b.val)) = decide (x = a.val ∨ x = b.val) := by
        rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
      have hb2 : ((x == c.val) || (x == d.val)) = decide (x = c.val ∨ x = d.val) := by
        rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
      rw [hb1, hb2] at hbad
      simp only [h1', h2', decide_true, decide_false] at hbad
      revert hbad hp
      generalize n = k
      intro hp hbad
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> first | (simp_all; done) | (simp_all; omega)
  · -- een restkant buiten de twee paarlijnen ligt in geen driehoek
    rw [List.any_eq_true] at htri
    obtain ⟨u, hu, htri⟩ := htri
    rw [List.any_eq_true] at htri
    obtain ⟨v, hv, hb⟩ := htri
    rw [List.mem_range] at hu hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨⟨hR, hnE⟩, hnT⟩ := hb
    set U : P := ⟨u, hu⟩
    set V : P := ⟨v, hv⟩
    obtain ⟨hUV, L, hL, h3, hUL, hVL⟩ := line_of_Rb (K := K) h hsk (u := U) (v := V) hR
    have h2 := h.size L hL
    -- L is geen paarlijn
    have notpair : L.card ≠ 2 := by
      intro hc2
      have hLE : L ∈ Q.filter (fun L => L.card = 2) := mem2.mpr ⟨hL, hc2⟩
      rw [hE, mem_insert, mem_singleton] at hLE
      have hLuv := eq_pair_of_card hc2 hUV hUL hVL
      have : inE a.val b.val c.val d.val u v = true := by
        rw [inE_iff]
        rcases hLE with hLE | hLE
        · rw [hLE] at hLuv
          rcases pair_cases hLuv hUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · right; left; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
        · rw [hLE] at hLuv
          rcases pair_cases hLuv hUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; right; left; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · right; right; right; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      rw [hnE] at this
      exact Bool.false_ne_true this
    have hc3 : L.card = 3 := by omega
    -- het derde punt W
    have hrest : ((L.erase U).erase V).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hUV, hVL⟩), card_erase_of_mem hUL, hc3]
    obtain ⟨W, hW⟩ := card_eq_one.mp hrest
    have hWmem : W ∈ (L.erase U).erase V := by rw [hW]; exact mem_singleton_self W
    simp only [mem_erase] at hWmem
    obtain ⟨hWV, hWU, hWL⟩ := hWmem
    -- geen van de twee kanten UW, VW is een paarlijn
    have noE : ∀ {Y : P}, Y ∈ L → Y ≠ W → inE a.val b.val c.val d.val Y.val W.val = false := by
      intro Y hY hYW
      by_contra hc
      rw [Bool.not_eq_false, inE_iff] at hc
      have hab2 : ∀ {p q : P}, ({p, q} : Line) ∈ Q → ({p, q} : Line).card = 2 →
          (Y = p ∧ W = q ∨ Y = q ∧ W = p) → False := by
        intro p q hpq hc2 hyw
        have hY' : Y ∈ ({p, q} : Line) := by rcases hyw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hW' : W ∈ ({p, q} : Line) := by rcases hyw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        have := uniek h hL hpq hYW hY hWL hY' hW'
        rw [this, hc2] at hc3
        exact absurd hc3 (by norm_num)
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab2 he1.1 he1.2 (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact hab2 he1.1 he1.2 (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact hab2 he2.1 he2.2 (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
      · exact hab2 he2.1 he2.2 (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
    have hok : triOK K a.val b.val c.val d.val u v = true := by
      unfold triOK
      rw [List.any_eq_true]
      refine ⟨W.val, List.mem_range.mpr W.isLt, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨Rb_of_line h hsk hL (by omega) (Ne.symm hWU) hUL hWL,
        Rb_of_line h hsk hL (by omega) (Ne.symm hWV) hVL hWL⟩, noE hUL (Ne.symm hWU)⟩,
        noE hVL (Ne.symm hWV)⟩
    rw [hnT] at hok
    exact Bool.false_ne_true hok


end EFLLeeg15
