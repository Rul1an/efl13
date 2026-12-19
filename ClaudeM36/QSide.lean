module
public import ClaudeM36.Centre
public import ClaudeM36.StarIso
public import EFL13.M33Three.TwoQuadTypes
public import EFL13.M22.Kernel
@[expose] public section

/-!
# Schakel 1: de kant van Q

Voor een lineaire familie `Q` met twee verschillende quads `A`, `B` en een centrum `p ∉ A ∪ B` met
triplegraad ≥ 4:
* `starOf Q p` (de triples door `p`, zonder `p`) is een ster (`StarIso.Star`);
* elk randtype ligt in {OO, OA, OB, OI, AB};
* de capaciteiten en klassegroottes volgen uit |A ∩ B| = h ≤ 1;
* met `outside_centre` en `EFLTwoQuadTypes.disjoint/intersecting` bestaat een opgeslagen wortel met
  precies dezelfde telvector.
Kleuren: 0 = O (buiten), 1 = alleen A, 2 = alleen B, 3 = A ∩ B, 4 = het centrum.
-/

namespace ClaudeM36
open Finset EFL13Geometry StarIso

def colOf (A B : Line) (p : Fin 13) (x : Fin 13) : Fin 5 :=
  if x = p then 4 else if x ∈ A then (if x ∈ B then 3 else 1) else (if x ∈ B then 2 else 0)

def starOf (Q : Family) (p : Fin 13) : Finset (Finset (Fin 13)) :=
  ((triples Q).filter (fun T => p ∈ T)).image (fun T => T.erase p)

def t00 : Multiset (Fin 5) := {0,0}
def t01 : Multiset (Fin 5) := {0,1}
def t02 : Multiset (Fin 5) := {0,2}
def t03 : Multiset (Fin 5) := {0,3}
def t12 : Multiset (Fin 5) := {1,2}

/-- De telvector van een ster (volgorde van `EFLTwoQuadTypes.Counts`: OO, OA, OB, OI, AB). -/
def counts (col : Fin 13 → Fin 5) (E : Finset (Finset (Fin 13))) : EFLTwoQuadTypes.Counts :=
  let M := E.val.map (typ col)
  ⟨M.count t00, M.count t01, M.count t02, M.count t03, M.count t12⟩

/-- Ontbinding van een multiset van randtypen die alleen de vijf typen bevat. -/
theorem decomp (M : Multiset (Multiset (Fin 5)))
    (h : ∀ t ∈ M, t = t00 ∨ t = t01 ∨ t = t02 ∨ t = t03 ∨ t = t12) :
    M = M.count t00 • {t00} + M.count t01 • {t01} + M.count t02 • {t02} + M.count t03 • {t03} +
      M.count t12 • {t12} := by
  have d : t00 ≠ t01 ∧ t00 ≠ t02 ∧ t00 ≠ t03 ∧ t00 ≠ t12 ∧ t01 ≠ t02 ∧ t01 ≠ t03 ∧ t01 ≠ t12 ∧
      t02 ≠ t03 ∧ t02 ≠ t12 ∧ t03 ≠ t12 := by decide
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := d
  ext s
  simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hs : s = t00 ∨ s = t01 ∨ s = t02 ∨ s = t03 ∨ s = t12
  · rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
        d6.symm, d7.symm, d8.symm, d9.symm, d10.symm]
  · have : M.count s = 0 := Multiset.count_eq_zero.mpr (fun hm => hs (h s hm))
    push Not at hs
    obtain ⟨h0, h1, h2, h3, h4⟩ := hs
    simp [this, h0, h1, h2, h3, h4]

section
variable {Q : Family} (lin : Linear Q) {A B : Line} (hA : A ∈ Q) (hB : B ∈ Q)
  (hA4 : A.card = 4) (hB4 : B.card = 4) {p : Fin 13} (pA : p ∉ A) (pB : p ∉ B)

include lin in
theorem star_of : StarIso.Star (starOf Q p) := by
  constructor
  · intro e he
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    have h3 := (mem_filter.mp (mem_filter.mp hT).1).2
    rw [card_erase_of_mem (mem_filter.mp hT).2, h3]
  · intro e he f hf ne
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hf
    have hTU : T ≠ U := fun h => ne (by rw [h])
    have small := lin T (mem_filter.mp (mem_filter.mp hT).1).1 U (mem_filter.mp (mem_filter.mp hU).1).1 hTU
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have sub : ({p, x} : Finset (Fin 13)) ⊆ T ∩ U := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_inter.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp hU).2⟩
      · rw [mem_singleton.mp hy]
        exact mem_inter.mpr ⟨mem_of_mem_erase hx, mem_of_mem_erase hx'⟩
    have two : ({p, x} : Finset (Fin 13)).card = 2 := card_pair (Ne.symm (ne_of_mem_erase hx))
    have := card_le_card sub
    omega

theorem star_card : (starOf Q p).card = tdeg Q p := by
  unfold starOf tdeg
  refine card_image_of_injOn ?_
  intro T hT U hU eq
  have hpT := (mem_filter.mp hT).2
  have hpU := (mem_filter.mp hU).2
  simp only at eq
  rw [← insert_erase hpT, ← insert_erase hpU, eq]

include lin hA hA4 in
/-- Een rand van de ster heeft hoogstens één punt in `A`. -/
theorem edge_A {e : Finset (Fin 13)} (he : e ∈ starOf Q p) {x y : Fin 13} (hx : x ∈ e) (hy : y ∈ e)
    (hxA : x ∈ A) (hyA : y ∈ A) : x = y := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp he
  have hT3 := (mem_filter.mp (mem_filter.mp hT).1).2
  have ne : T ≠ A := by intro h; rw [h] at hT3; omega
  have small := lin T (mem_filter.mp (mem_filter.mp hT).1).1 A hA ne
  by_contra hxy
  have sub : ({x, y} : Finset (Fin 13)) ⊆ T ∩ A := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨mem_of_mem_erase hx, hxA⟩
    · rw [mem_singleton.mp hz]
      exact mem_inter.mpr ⟨mem_of_mem_erase hy, hyA⟩
  have := card_le_card sub
  rw [card_pair hxy] at this
  omega

include lin hA hB hA4 hB4 in
theorem five_types : ∀ t ∈ (starOf Q p).val.map (typ (colOf A B p)),
    t = t00 ∨ t = t01 ∨ t = t02 ∨ t = t03 ∨ t = t12 := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp ht
  have he' : e ∈ starOf Q p := he
  have two := (star_of lin).two e he'
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp two
  have hpe : ∀ z ∈ ({x, y} : Finset (Fin 13)), z ≠ p := by
    obtain ⟨T, _, hT⟩ := mem_image.mp he'
    intro z hz
    rw [← hT] at hz
    exact ne_of_mem_erase hz
  have xp := hpe x (by simp)
  have yp := hpe y (by simp)
  have nA : ¬ (x ∈ A ∧ y ∈ A) := fun h => hxy (edge_A lin hA hA4 he' (by simp) (by simp) h.1 h.2)
  have nB : ¬ (x ∈ B ∧ y ∈ B) := fun h => hxy (edge_A lin hB hB4 he' (by simp) (by simp) h.1 h.2)
  have tp : typ (colOf A B p) {x, y} = {colOf A B p x, colOf A B p y} := by
    unfold typ
    rw [Finset.insert_val_of_notMem (show x ∉ ({y} : Finset (Fin 13)) by simpa using hxy),
      Multiset.map_cons, Finset.singleton_val, Multiset.map_singleton]
    rfl
  have cx : colOf A B p x = if x ∈ A then (if x ∈ B then 3 else 1) else (if x ∈ B then 2 else 0) := by
    simp [colOf, xp]
  have cy : colOf A B p y = if y ∈ A then (if y ∈ B then 3 else 1) else (if y ∈ B then 2 else 0) := by
    simp [colOf, yp]
  rw [tp, cx, cy]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp only [hxA, hxB, hyA, hyB, ↓reduceIte] <;>
    first | decide | (exfalso; exact nA ⟨hxA, hyA⟩) | (exfalso; exact nB ⟨hxB, hyB⟩)

/-- Kleur `c` komt alleen voor in de verwachte klasse. -/
theorem class_sub (c : Fin 5) (S : Finset (Fin 13))
    (h : ∀ x, x ≠ p → colOf A B p x = c → x ∈ S) (hp : c ≠ 4) :
    (univ.filter (fun x => colOf A B p x = c)).card ≤ S.card := by
  apply card_le_card
  intro x hx
  have hc := (mem_filter.mp hx).2
  by_cases hxp : x = p
  · subst hxp
    simp [colOf] at hc
    exact absurd hc.symm hp
  · exact h x hxp hc

include lin in
/-- Gebruik van kleur `c` door de ster is hoogstens de klassegrootte. -/
theorem use_le (c : Fin 5) :
    ∑ e ∈ starOf Q p, (typ (colOf A B p) e).count c ≤
      (univ.filter (fun x => colOf A B p x = c)).card := by
  rw [← covered_colour (star_of lin) (colOf A B p) c]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

include lin hA hB hA4 hB4 in
theorem use_eq (c : Fin 5) :
    ∑ e ∈ starOf Q p, (typ (colOf A B p) e).count c =
      (counts (colOf A B p) (starOf Q p)).oo * t00.count c +
      (counts (colOf A B p) (starOf Q p)).oa * t01.count c +
      (counts (colOf A B p) (starOf Q p)).ob * t02.count c +
      (counts (colOf A B p) (starOf Q p)).oi * t03.count c +
      (counts (colOf A B p) (starOf Q p)).ab * t12.count c := by
  rw [sum_typ, decomp _ (five_types lin hA hB hA4 hB4)]
  simp [counts, Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add, Multiset.sum_nsmul]

include lin hA hB hA4 hB4 in
theorem card_eq : (starOf Q p).card =
    (counts (colOf A B p) (starOf Q p)).oo + (counts (colOf A B p) (starOf Q p)).oa +
    (counts (colOf A B p) (starOf Q p)).ob + (counts (colOf A B p) (starOf Q p)).oi +
    (counts (colOf A B p) (starOf Q p)).ab := by
  have h := congrArg Multiset.card (decomp _ (five_types lin hA hB hA4 hB4 (p := p)))
  simp only [Multiset.card_map, Finset.card_val, Multiset.card_add, Multiset.card_nsmul,
    Multiset.card_singleton, mul_one] at h
  simpa [counts] using h

include lin hA hB hA4 hB4 pA pB in
/-- **Schakel 1.** Capaciteiten, klassegroottes en graad van de werkelijke ster. -/
theorem capacities (h : (A ∩ B).card ≤ 1) :
    2*(counts (colOf A B p) (starOf Q p)).oo + (counts (colOf A B p) (starOf Q p)).oa + (counts (colOf A B p) (starOf Q p)).ob + (counts (colOf A B p) (starOf Q p)).oi ≤ 4 + (A ∩ B).card ∧ (counts (colOf A B p) (starOf Q p)).oa + (counts (colOf A B p) (starOf Q p)).ab ≤ 4 - (A ∩ B).card ∧
    (counts (colOf A B p) (starOf Q p)).ob + (counts (colOf A B p) (starOf Q p)).ab ≤ 4 - (A ∩ B).card ∧ (counts (colOf A B p) (starOf Q p)).oi ≤ (A ∩ B).card ∧
    (counts (colOf A B p) (starOf Q p)).oo + (counts (colOf A B p) (starOf Q p)).oa + (counts (colOf A B p) (starOf Q p)).ob + (counts (colOf A B p) (starOf Q p)).oi + (counts (colOf A B p) (starOf Q p)).ab = tdeg Q p := by
  have k0 : t00.count 0 = 2 ∧ t01.count 0 = 1 ∧ t02.count 0 = 1 ∧ t03.count 0 = 1 ∧ t12.count 0 = 0 := by decide
  have k1 : t00.count 1 = 0 ∧ t01.count 1 = 1 ∧ t02.count 1 = 0 ∧ t03.count 1 = 0 ∧ t12.count 1 = 1 := by decide
  have k2 : t00.count 2 = 0 ∧ t01.count 2 = 0 ∧ t02.count 2 = 1 ∧ t03.count 2 = 0 ∧ t12.count 2 = 1 := by decide
  have k3 : t00.count 3 = 0 ∧ t01.count 3 = 0 ∧ t02.count 3 = 0 ∧ t03.count 3 = 1 ∧ t12.count 3 = 0 := by decide
  have u0 := (use_eq lin hA hB hA4 hB4 (p := p) 0).symm.trans_le (use_le lin (A := A) (B := B) (p := p) 0)
  have u1 := (use_eq lin hA hB hA4 hB4 (p := p) 1).symm.trans_le (use_le lin (A := A) (B := B) (p := p) 1)
  have u2 := (use_eq lin hA hB hA4 hB4 (p := p) 2).symm.trans_le (use_le lin (A := A) (B := B) (p := p) 2)
  have u3 := (use_eq lin hA hB hA4 hB4 (p := p) 3).symm.trans_le (use_le lin (A := A) (B := B) (p := p) 3)
  rw [k0.1, k0.2.1, k0.2.2.1, k0.2.2.2.1, k0.2.2.2.2] at u0
  rw [k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2] at u1
  rw [k2.1, k2.2.1, k2.2.2.1, k2.2.2.2.1, k2.2.2.2.2] at u2
  rw [k3.1, k3.2.1, k3.2.2.1, k3.2.2.2.1, k3.2.2.2.2] at u3
  -- klassegrenzen
  have hU : (A ∪ B).card + (A ∩ B).card = 8 := by rw [card_union_add_card_inter, hA4, hB4]
  have c0 := class_sub (A := A) (B := B) (p := p) 0 ((univ \ (A ∪ B)).erase p) (fun x hx hc => by
    simp only [colOf, hx, ↓reduceIte] at hc
    refine mem_erase.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ x, ?_⟩⟩
    intro hm
    rcases mem_union.mp hm with h1 | h1 <;> split_ifs at hc <;> simp_all) (by decide)
  have c1 := class_sub (A := A) (B := B) (p := p) 1 (A \ B) (fun x hx hc => by
    simp only [colOf, hx, ↓reduceIte] at hc
    split_ifs at hc with h1 h2 h3 <;> first | exact mem_sdiff.mpr ⟨h1, h2⟩ | simp_all) (by decide)
  have c2 := class_sub (A := A) (B := B) (p := p) 2 (B \ A) (fun x hx hc => by
    simp only [colOf, hx, ↓reduceIte] at hc
    split_ifs at hc with h1 h2 h3 <;> first | exact mem_sdiff.mpr ⟨h3, h1⟩ | simp_all) (by decide)
  have c3 := class_sub (A := A) (B := B) (p := p) 3 (A ∩ B) (fun x hx hc => by
    simp only [colOf, hx, ↓reduceIte] at hc
    split_ifs at hc with h1 h2 h3 <;> first | exact mem_inter.mpr ⟨h1, h2⟩ | simp_all) (by decide)
  have s0 : ((univ \ (A ∪ B)).erase p).card = 12 - (A ∪ B).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ p, by simp [pA, pB]⟩),
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have s1 : (A \ B).card + (A ∩ B).card = 4 := by rw [card_sdiff_add_card_inter, hA4]
  have s2 : (B \ A).card + (A ∩ B).card = 4 := by
    have := card_sdiff_add_card_inter B A
    rw [inter_comm, hB4] at this
    exact this
  have dg := (card_eq lin hA hB hA4 hB4 (p := p)).symm.trans (star_card (Q := Q) (p := p))
  refine ⟨by omega, by omega, by omega, by omega, dg⟩

include lin hA hB hA4 hB4 pA pB in
/-- Toepassing op Codex' catalogus bij disjuncte quads (geen normaalpositie nodig). -/
theorem root_disjoint (hI : (A ∩ B).card = 0)
    (deg : 4 ≤ tdeg Q p) :
    ∃ r ∈ EFLTwoQuadTypes.roots0, EFLTwoQuadTypes.signature 15 240 8 r = counts (colOf A B p) (starOf Q p) := by
  obtain ⟨u0, u1, u2, u3, dg⟩ := capacities lin hA hB hA4 hB4 pA pB (by omega)
  rw [hI] at u0 u1 u2 u3
  obtain ⟨r, hr, hs⟩ := EFLTwoQuadTypes.disjoint (u := (counts (colOf A B p) (starOf Q p)).oo)
    (a := (counts (colOf A B p) (starOf Q p)).oa) (b := (counts (colOf A B p) (starOf Q p)).ob)
    (x := (counts (colOf A B p) (starOf Q p)).ab) (by omega) (by omega) (by omega) (by omega)
  refine ⟨r, hr, ?_⟩
  rw [hs]
  have : (counts (colOf A B p) (starOf Q p)).oi = 0 := by omega
  cases hc : counts (colOf A B p) (starOf Q p)
  simp_all

include lin hA hB hA4 hB4 pA pB in
/-- Toepassing op Codex' catalogus bij snijdende quads (geen normaalpositie nodig). -/
theorem root_intersecting (hI : (A ∩ B).card = 1)
    (deg : 4 ≤ tdeg Q p) :
    ∃ r ∈ EFLTwoQuadTypes.roots1, EFLTwoQuadTypes.signature 15 120 7 r = counts (colOf A B p) (starOf Q p) := by
  obtain ⟨u0, u1, u2, u3, dg⟩ := capacities lin hA hB hA4 hB4 pA pB (by omega)
  rw [hI] at u0 u1 u2 u3
  obtain ⟨r, hr, hs⟩ := EFLTwoQuadTypes.intersecting (u := (counts (colOf A B p) (starOf Q p)).oo)
    (a := (counts (colOf A B p) (starOf Q p)).oa) (b := (counts (colOf A B p) (starOf Q p)).ob)
    (i := (counts (colOf A B p) (starOf Q p)).oi) (x := (counts (colOf A B p) (starOf Q p)).ab)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨r, hr, hs⟩

end

end ClaudeM36
