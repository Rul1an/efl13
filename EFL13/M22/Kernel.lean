module
public import EFL13.PairCompletion
@[expose] public section

namespace EFL13RankSixCatalogue
open Finset EFL13Geometry EFL13Completion

abbrev Row := Nat × Nat

def line (m : Nat) : Line := univ.filter (fun x : Fin 13 => m.testBit x.val)

theorem mem_line {m : Nat} {x : Fin 13} : x ∈ line m ↔ m.testBit x.val = true := by
  simp [line]

def family (rows : List Row) : Family := (rows.map (fun r => line r.1)).toFinset

def checksColors (rows : List Row) : Bool :=
  rows.all (fun r => decide (r.2 < 13) &&
    rows.all (fun s => r.1 == s.1 || (r.1 &&& s.1) == 0 || r.2 != s.2))

theorem colors_sound {rows : List Row} (ok : checksColors rows = true) :
    Colorable (family rows) := by
  have witness (L : ↥(family rows)) : ∃ r ∈ rows, line r.1 = L.val := by
    simpa [family] using L.property
  let row (L : ↥(family rows)) := (witness L).choose
  have chosen (L : ↥(family rows)) : row L ∈ rows ∧ line (row L).1 = L.val :=
    (witness L).choose_spec
  have tests (L : ↥(family rows)) := List.all_eq_true.mp ok (row L) (chosen L).1
  let color (L : ↥(family rows)) : Fin 13 := ⟨(row L).2,
    of_decide_eq_true (Bool.and_eq_true_iff.mp (tests L)).1⟩
  refine ⟨color, ?_⟩
  intro L M hne ⟨x, hxL, hxM⟩ hc
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (tests L)).2 (row M) (chosen M).1
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at he
  rcases he with (hm | hi) | hc'
  · exact hne (Subtype.ext ((chosen L).2.symm.trans ((congrArg line hm).trans (chosen M).2)))
  · have hl := mem_line.mp ((chosen L).2.symm ▸ hxL)
    have hr := mem_line.mp ((chosen M).2.symm ▸ hxM)
    have eq := congrArg (fun b : Nat => b.testBit x.val) hi
    simp [hl, hr] at eq
  · exact hc' (congrArg Fin.val hc)

def checksPairs (rows : List Row) : Bool :=
  (List.range 13).all (fun x => (List.range 13).all (fun y =>
    x == y || (rows.filter (fun r => r.1.testBit x && r.1.testBit y)).length == 1))

private theorem pair_rows {rows : List Row} (ok : checksPairs rows = true)
    {x y : Fin 13} (diff : x ≠ y) :
    ∃ r, rows.filter (fun r => r.1.testBit x.val && r.1.testBit y.val) = [r] := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok x.val (List.mem_range.mpr x.isLt))
    y.val (List.mem_range.mpr y.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with he | one
  · exact (diff (Fin.ext he)).elim
  · exact List.length_eq_one_iff.mp one

theorem pairs_sound {rows : List Row} (ok : checksPairs rows = true) :
    Linear (family rows) ∧ Covers (family rows) := by
  have witness {L : Line} (h : L ∈ family rows) : ∃ r ∈ rows, line r.1 = L := by
    simpa [family] using h
  have match_of {L : Line} {x y : Fin 13} (h : L ∈ family rows) (hx : x ∈ L) (hy : y ∈ L) :
      ∃ s ∈ rows.filter (fun r => r.1.testBit x.val && r.1.testBit y.val), line s.1 = L := by
    obtain ⟨r, hr, rfl⟩ := witness h
    exact ⟨r, List.mem_filter.mpr ⟨hr, Bool.and_eq_true_iff.mpr ⟨mem_line.mp hx, mem_line.mp hy⟩⟩, rfl⟩
  constructor
  · intro L hL M hM diff
    by_contra hb
    have hc : 1 < (L ∩ M).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hc
    obtain ⟨r, hr⟩ := pair_rows ok hxy
    obtain ⟨l, hl, hle⟩ := match_of hL (mem_inter.mp hx).1 (mem_inter.mp hy).1
    obtain ⟨m, hm, hme⟩ := match_of hM (mem_inter.mp hx).2 (mem_inter.mp hy).2
    rw [hr, List.mem_singleton] at hl hm
    exact diff (hle.symm.trans ((congrArg (fun s : Row => line s.1) (hl.trans hm.symm)).trans hme))
  · intro x y hxy
    obtain ⟨r, hr⟩ := pair_rows ok hxy
    have hmem : r ∈ rows.filter (fun r => r.1.testBit x.val && r.1.testBit y.val) := by
      simp [hr]
    obtain ⟨hrow, hbits⟩ := List.mem_filter.mp hmem
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hbits
    exact ⟨line r.1, by exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hrow,rfl⟩), mem_line.mpr hx, mem_line.mpr hy⟩

/-- Relabel the points of every line with the same permutation. -/
def permFamily (p : Equiv.Perm (Fin 13)) (F : Family) : Family :=
  F.image (fun L => L.map p.toEmbedding)

/-- A point permutation preserves line colourability. -/
theorem colorable_of_permFamily {F : Family} (p : Equiv.Perm (Fin 13))
    (h : Colorable (permFamily p F)) : Colorable F := by
  obtain ⟨color, proper⟩ := h
  let send (L : ↥F) : ↥(permFamily p F) :=
    ⟨L.val.map p.toEmbedding, mem_image.mpr ⟨L.val, L.property, rfl⟩⟩
  refine ⟨fun L => color (send L), fun L M hne hmeet => proper _ _ ?_ ?_⟩
  · intro he
    exact hne (Subtype.ext (map_injective _ (congrArg Subtype.val he)))
  · obtain ⟨x, hxL, hxM⟩ := hmeet
    exact ⟨p x, mem_map.mpr ⟨x,hxL,rfl⟩, mem_map.mpr ⟨x,hxM,rfl⟩⟩

theorem colorable_permFamily {F : Family} (p : Equiv.Perm (Fin 13))
    (h : Colorable F) : Colorable (permFamily p F) := by
  apply colorable_of_permFamily p.symm
  have e : permFamily p.symm (permFamily p F) = F := by
    ext L
    simp [permFamily, mem_image, map_map]
  rwa [e]


end EFL13RankSixCatalogue
