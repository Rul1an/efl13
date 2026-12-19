module
public import EFL13.Outer.OuterCore
public import EFL13.Spiegel
public import EFL13.PairCompletion
public import Mathlib.Algebra.Group.Fin.Basic
@[expose] public section

/-! Colouring witnesses for the final classes and the assembled theorem. A row
`w = mask * 16 + value` gives a line its centre (reflection) or its colour (literal). -/
namespace EFLOuter
open Finset EFL13Geometry

def lookup (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => if w / 16 = m then w % 16 else lookup m ws

theorem lookup_spec {m : ℕ} : ∀ {ws : List ℕ}, (∃ w ∈ ws, w / 16 = m) →
    ∃ w ∈ ws, w / 16 = m ∧ lookup m ws = w % 16
  | [], h => by simp at h
  | w :: ws, h => by
    by_cases e : w / 16 = m
    · exact ⟨w, List.mem_cons_self, e, by simp [lookup, e]⟩
    · obtain ⟨v, hv, ev⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact absurd ev e
      · obtain ⟨u, hu, eu, lu⟩ := lookup_spec ⟨v, hv, ev⟩
        exact ⟨u, List.mem_cons_of_mem _ hu, eu, by simp [lookup, e, lu]⟩

def labN (labs j : ℕ) : Fin 13 := ⟨digit labs j, digit_lt _ _⟩

def cenN (rows : List ℕ) (r : ℕ) : Fin 13 := ⟨lookup r rows % 13, Nat.mod_lt _ (by decide)⟩

/-- Labels `labs` (a bijection onto Fin 13) and centres `rows` satisfy the hypotheses of
`EFLReflection.proper_of_reflections` on the lines `rep`. -/
def reflOK (rep : List ℕ) (labs : ℕ) (rows : List ℕ) : Bool :=
  img labs 8191 == 8191 &&
  rep.all (fun r => (List.range 13).all fun i => r.testBit i → (List.range 13).any fun j =>
      r.testBit j && decide (labN labs j = cenN rows r - labN labs i)) &&
  rep.all (fun r => rep.all fun s => r == s || (List.range 13).all fun i =>
      !(r.testBit i && s.testBit i && decide (cenN rows r - labN labs i = labN labs i) &&
        decide (cenN rows s - labN labs i = labN labs i)))

/-- A literal colouring of the lines `rep` and of every pair outside them. -/
def litOK (rep rows : List ℕ) : Bool :=
  rep.all (fun r => rows.any fun w => w / 16 == r) &&
  (List.range 13).all (fun i => (List.range 13).all fun j => decide (i < j) →
      (rep.any fun r => r.testBit i && r.testBit j) || rows.any fun w => w / 16 == 2 ^ i + 2 ^ j) &&
  rows.all (fun a => rows.all fun b => a % 16 % 13 != b % 16 % 13 || a / 16 == b / 16 ||
      (a / 16 &&& b / 16) == 0)

def finalOK (code : ℕ) : List ℕ → Bool
  | 0 :: labs :: rows => reflOK (unpack 16 code) labs rows
  | 1 :: rows => litOK (unpack 16 code) rows
  | _ => false

private theorem colourable_of {Q : Family} {C : Type} (c : Line → C) (inj : C → Fin 13)
    (hinj : Function.Injective inj)
    (proper : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) :
    EFL13Completion.Colorable Q :=
  ⟨fun L => inj (c L.val), fun L M ne ⟨x, hx, hy⟩ e => proper _ L.2 _ M.2
    (fun h => ne (Subtype.ext h)) ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩ (hinj e)⟩

private theorem in_rep {Q D : Family} {τ : Fin 13 ↪ Fin 13} {rep : List ℕ}
    (himg : D.image (fun L => mask (L.map τ)) = rep.toFinset)
    (all : ∀ L ∈ Q, 3 ≤ L.card → L ∈ D) {L : Line} (hL : L ∈ Q) (big : 3 ≤ L.card) :
    mask (L.map τ) ∈ rep := by
  have : mask (L.map τ) ∈ rep.toFinset := by rw [← himg]; exact mem_image_of_mem _ (all L hL big)
  exact List.mem_toFinset.mp this

theorem colour_reflection {Q D : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : Linear Q)
    {τ : Fin 13 ↪ Fin 13} {code labs : ℕ} {rows : List ℕ}
    (himg : D.image (fun L => mask (L.map τ)) = (unpack 16 code).toFinset)
    (all : ∀ L ∈ Q, 3 ≤ L.card → L ∈ D) (ok : reflOK (unpack 16 code) labs rows = true) :
    EFL13Completion.Colorable Q := by
  simp only [reflOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at ok
  obtain ⟨⟨surj, closedC⟩, ownersC⟩ := ok
  let label : Fin 13 → Fin 13 := fun x => pf labs (τ x)
  let center : Line → Fin 13 := fun L => cenN rows (mask (L.map τ))
  have inject : Function.Injective label := (pf_injective surj).comp τ.injective
  have closed : ∀ L ∈ Q, 3 ≤ L.card → EFLReflection.Reflects label L (center L) := by
    intro L hL big x hx
    have bx := (bit_mask (L.map τ) (τ x)).mpr (mem_map_of_mem τ hx)
    have h := closedC _ (in_rep himg all hL big) _ (τ x).isLt
    simp only [bx, true_implies] at h
    obtain ⟨j, hj, bj, eq⟩ := h
    obtain ⟨y, hy, ey⟩ := mem_map.mp ((bit_mask (L.map τ) ⟨j, hj⟩).mp bj)
    refine ⟨y, hy, ?_⟩
    change pf labs (τ y) = _
    rw [ey]
    exact eq
  have owners : EFLReflection.FixedOwners Q label center := by
    intro A hA B hB bigA bigB x xa xb fa fb
    have h := ownersC _ (in_rep himg all hA bigA) _ (in_rep himg all hB bigB)
    rcases h with e | h
    · exact map_injective τ (mask_injective e)
    · have := h _ (τ x).isLt
      simp [(bit_mask _ _).mpr (mem_map_of_mem τ xa), (bit_mask _ _).mpr (mem_map_of_mem τ xb)] at this
      rcases this with h | h
      · exact absurd fa h
      · exact absurd fb h
  exact colourable_of _ id Function.injective_id
    (EFLReflection.proper_of_reflections Q label inject center size linear closed owners)

theorem colour_literal {Q D : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : Linear Q)
    {τ : Fin 13 ↪ Fin 13} {code : ℕ} {rows : List ℕ} (sub : D ⊆ Q)
    (himg : D.image (fun L => mask (L.map τ)) = (unpack 16 code).toFinset)
    (all : ∀ L ∈ Q, 3 ≤ L.card → L ∈ D) (long : ∀ L ∈ D, 3 ≤ L.card)
    (ok : litOK (unpack 16 code) rows = true) : EFL13Completion.Colorable Q := by
  simp only [litOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, List.mem_range, decide_eq_true_eq, bne_iff_ne, ne_eq] at ok
  obtain ⟨⟨named, pairs⟩, distinct⟩ := ok
  have row (L : Line) (hL : L ∈ Q) : ∃ w ∈ rows, w / 16 = mask (L.map τ) := by
    by_cases big : 3 ≤ L.card
    · exact named _ (in_rep himg all hL big)
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (show L.card = 2 by have := size L hL; omega)
    have free : ∀ r ∈ unpack 16 code, ¬ (r.testBit (τ a).val = true ∧ r.testBit (τ b).val = true) := by
      rintro r hr ⟨ra, rb⟩
      have : r ∈ (unpack 16 code).toFinset := List.mem_toFinset.mpr hr
      rw [← himg] at this
      obtain ⟨M, hM, rfl⟩ := mem_image.mp this
      have aM := (mem_map' τ).mp ((bit_mask _ _).mp ra)
      have bM := (mem_map' τ).mp ((bit_mask _ _).mp rb)
      have ne : ({a, b} : Line) ≠ M := fun e => by have := long M hM; rw [← e, card_pair ab] at this; omega
      have inside : ({a, b} : Line) ⊆ {a, b} ∩ M := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨by simp, aM⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨by simp, bM⟩
      have := linear _ hL M (sub hM) ne
      have := card_le_card inside
      rw [card_pair ab] at this
      omega
    have tab : τ a ≠ τ b := fun e => ab (τ.injective e)
    have value : mask (({a, b} : Line).map τ) = 2 ^ (τ a).val + 2 ^ (τ b).val := by
      rw [map_insert, map_singleton, mask, sum_pair tab]
    rw [value]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne tab) with lt | lt
    · rcases pairs _ (τ a).isLt _ (τ b).isLt lt with ⟨r, hr, ra, rb⟩ | h
      · exact absurd ⟨ra, rb⟩ (free r hr)
      · exact h
    · rcases pairs _ (τ b).isLt _ (τ a).isLt lt with ⟨r, hr, rb, ra⟩ | h
      · exact absurd ⟨ra, rb⟩ (free r hr)
      · rw [add_comm]; exact h
  let colour : Line → Fin 13 := fun L => ⟨lookup (mask (L.map τ)) rows % 13, Nat.mod_lt _ (by decide)⟩
  refine colourable_of colour id Function.injective_id ?_
  intro A hA B hB ne ⟨x, hx⟩ same
  obtain ⟨wa, ha, ea, la⟩ := lookup_spec (row A hA)
  obtain ⟨wb, hb, eb, lb⟩ := lookup_spec (row B hB)
  have values : wa % 16 % 13 = wb % 16 % 13 := by
    have := congrArg Fin.val same
    simp only [colour, la, lb] at this
    exact this
  rcases distinct wa ha wb hb with (h | h) | h
  · exact h values
  · rw [ea, eb] at h
    exact ne (map_injective τ (mask_injective h))
  · rw [ea, eb] at h
    have bit := congrArg (fun m => m.testBit (τ x).val) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at bit
    rw [(bit_mask _ _).mpr (mem_map_of_mem τ (mem_inter.mp hx).1),
      (bit_mask _ _).mpr (mem_map_of_mem τ (mem_inter.mp hx).2)] at bit
    exact absurd bit (by decide)

/-- A checked catalogue colours every linear family whose long-line lengths are `lens`. -/
theorem colour_of_catalogue (lens : List ℕ) (T : ℕ → Tab) (hlen : ∀ ℓ ∈ lens, 3 ≤ ℓ)
    (root : Tab.Mem 0 (T 0))
    (levels : ∀ i (h : i < lens.length), (T i).all (parentOK (T (i + 1)) lens[i]) = true)
    (final : (T lens.length).all finalOK = true)
    (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : Linear Q)
    (hcount : ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ) : EFL13Completion.Colorable Q := by
  obtain ⟨c, mem, placed⟩ := reach T linear hcount hlen root levels _ le_rfl
  obtain ⟨τ, D, sub, himg, all, long⟩ := placed_all hcount hlen placed
  obtain ⟨w, hw⟩ := Tab.all_mem final mem
  unfold finalOK at hw
  split at hw
  · exact colour_reflection size linear himg all hw
  · exact colour_literal size linear sub himg all long hw
  · exact absurd hw (by simp)

/-- The exact counts of an outer profile with lines of at most six points. -/
theorem counts_of {Q : Family} {lens : List ℕ} (cap : ∀ L ∈ Q, L.card ≤ 6)
    (c3 : count Q 3 = lens.count 3) (c4 : count Q 4 = lens.count 4)
    (c5 : count Q 5 = lens.count 5) (c6 : count Q 6 = lens.count 6) (top : ∀ ℓ ∈ lens, ℓ ≤ 6) :
    ∀ ℓ, 3 ≤ ℓ → count Q ℓ = lens.count ℓ := by
  intro ℓ low
  rcases (show ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5 ∨ ℓ = 6 ∨ 7 ≤ ℓ by omega) with rfl | rfl | rfl | rfl | big
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · have q : count Q ℓ = 0 :=
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun L hL e => by have := cap L hL; omega)
    have l : lens.count ℓ = 0 := List.count_eq_zero.mpr fun h => by have := top _ h; omega
    rw [q, l]

end EFLOuter
