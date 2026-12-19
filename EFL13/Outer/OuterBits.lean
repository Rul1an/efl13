module
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Fintype.Card
@[expose] public section

/-! Bit masks of lines on thirteen points, point maps packed as hexadecimal digits,
the generator of admissible new lines and a binary lookup table. Everything that the
kernel evaluates is structural recursion over `Nat` and `List`. -/
namespace EFLOuter
open Finset

abbrev Line := Finset (Fin 13)

def mask (a : Line) : ℕ := ∑ x ∈ a, 2 ^ x.val

theorem testBit_mask (a : Line) (i : ℕ) :
    (mask a).testBit i = true ↔ i ∈ a.map Fin.valEmbedding := by
  have h := Finset.toFinset_bitIndices_sum_two_pow (a.map Fin.valEmbedding)
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simpa [mask] using congrArg (i ∈ ·) h

theorem bit_mask (a : Line) (x : Fin 13) : (mask a).testBit x.val = true ↔ x ∈ a := by
  rw [testBit_mask]
  simp [Fin.val_inj]

theorem mask_injective : Function.Injective mask := by
  intro a b h
  ext x
  rw [← bit_mask, ← bit_mask, h]

/-! Point maps: digit `i` of `sig` in base 16, reduced modulo 13. -/
def digit (sig i : ℕ) : ℕ := (sig >>> (4 * i)) % 16 % 13

theorem digit_lt (sig i : ℕ) : digit sig i < 13 := Nat.mod_lt _ (by decide)

def pf (sig : ℕ) (i : Fin 13) : Fin 13 := ⟨digit sig i.val, digit_lt _ _⟩

def imgAux (sig m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => imgAux sig m n ||| (if m.testBit n = true then 2 ^ digit sig n else 0)

/-- The image of the mask `m` under the point map `sig`. -/
def img (sig m : ℕ) : ℕ := imgAux sig m 13

theorem testBit_imgAux (sig m n j : ℕ) :
    (imgAux sig m n).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ digit sig i = j := by
  induction n with
  | zero => simp [imgAux]
  | succ n ih =>
    simp only [imgAux, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hm, hd⟩ | h)
      · exact ⟨i, by omega, hm, hd⟩
      · by_cases hb : m.testBit n = true
        · rw [ite_eq_left hb, Nat.testBit_two_pow] at h
          exact ⟨n, by omega, hb, by simpa using h⟩
        · rw [ite_eq_right hb] at h
          simp at h
    · rintro ⟨i, hi, hm, hd⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, hm, hd⟩
      · right
        rw [ite_eq_left hm, Nat.testBit_two_pow]
        simpa using hd

theorem testBit_full {i : ℕ} (hi : i < 13) : (8191 : ℕ).testBit i = true := by
  have h := Nat.testBit_two_pow_sub_one 13 i
  simp only [show (2 : ℕ) ^ 13 - 1 = 8191 by rfl] at h
  rw [h]
  exact decide_eq_true hi

theorem pf_injective {sig : ℕ} (h : img sig 8191 = 8191) : Function.Injective (pf sig) := by
  apply Finite.injective_iff_surjective.mpr
  intro y
  have bit : (img sig 8191).testBit y.val = true := by rw [h]; exact testBit_full y.isLt
  obtain ⟨i, hi, _, hd⟩ := (testBit_imgAux sig 8191 13 y.val).mp bit
  exact ⟨⟨i, hi⟩, Fin.ext hd⟩

def emb (sig : ℕ) (h : img sig 8191 = 8191) : Fin 13 ↪ Fin 13 := ⟨pf sig, pf_injective h⟩

theorem img_mask (sig : ℕ) (e : Fin 13 ↪ Fin 13) (he : ∀ x, e x = pf sig x) (a : Line) :
    img sig (mask a) = mask (a.map e) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [img, testBit_imgAux, testBit_mask]
  simp only [mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, hm, hd⟩
    refine ⟨e ⟨i, hi⟩, ⟨⟨i, hi⟩, (bit_mask a ⟨i, hi⟩).mp hm, rfl⟩, ?_⟩
    rw [he]
    exact hd
  · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
    rw [he] at hy
    exact ⟨x.val, x.isLt, (bit_mask a x).mpr hx, hy⟩

/-! Admissible new lines: `k`-sets below `n` inside `avail` with no two points on one
line of `rep`. -/
def adj : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, y => (if r.testBit y = true then r else 0) ||| adj rs y

theorem testBit_adj (rep : List ℕ) (y z : ℕ) :
    (adj rep y).testBit z = true ↔ ∃ r ∈ rep, r.testBit y = true ∧ r.testBit z = true := by
  induction rep with
  | nil => simp [adj]
  | cons r rs ih =>
    simp only [adj, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    by_cases hb : r.testBit y = true
    · simp only [ite_eq_left hb]
      constructor
      · rintro (h | ⟨s, hs, h⟩)
        · exact ⟨r, Or.inl rfl, hb, h⟩
        · exact ⟨s, Or.inr hs, h⟩
      · rintro ⟨s, rfl | hs, h⟩
        · exact Or.inl h.2
        · exact Or.inr ⟨s, hs, h⟩
    · simp only [ite_eq_right hb, Nat.zero_testBit]
      constructor
      · rintro (h | ⟨s, hs, h⟩)
        · exact absurd h (by simp)
        · exact ⟨s, Or.inr hs, h⟩
      · rintro ⟨s, rfl | hs, h⟩
        · exact absurd h.1 hb
        · exact Or.inr ⟨s, hs, h⟩

def gen (rep : List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => [0]
  | 0, _ + 1, _ => []
  | n + 1, k + 1, avail =>
      (if k + 1 ≤ n then gen rep n (k + 1) avail else []) ++
      (if avail.testBit n = true then
        (gen rep n k (avail &&& (8191 ^^^ adj rep n))).map (· + 2 ^ n) else [])

theorem gen_complete (rep : List ℕ) (n : ℕ) : ∀ (k avail : ℕ) (S : Finset ℕ), n ≤ 13 →
    (∀ x ∈ S, x < n) → S.card = k → (∀ x ∈ S, avail.testBit x = true) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (adj rep x).testBit y = false) →
    ∑ x ∈ S, 2 ^ x ∈ gen rep n k avail := by
  induction n with
  | zero =>
    intro k avail S _ low card _ _
    have empty : S = ∅ := eq_empty_of_forall_notMem fun x hx => by have := low x hx; omega
    subst empty
    subst card
    simp [gen]
  | succ n ih =>
    intro k avail S bound low card inside apart
    cases k with
    | zero =>
      rw [card_eq_zero] at card
      subst card
      simp [gen]
    | succ k =>
      simp only [gen, List.mem_append]
      by_cases top : n ∈ S
      · right
        rw [ite_eq_left (inside n top), ← add_sum_erase S _ top]
        refine List.mem_map.mpr ⟨_, ih k _ (S.erase n) (by omega) ?_ ?_ ?_ ?_, by omega⟩
        · intro x hx
          have := low x (mem_of_mem_erase hx)
          have := ne_of_mem_erase hx
          omega
        · rw [card_erase_of_mem top, card]
          rfl
        · intro x hx
          have xS := mem_of_mem_erase hx
          have small : x < 13 := by have := low x xS; omega
          rw [Nat.testBit_and, Nat.testBit_xor, testBit_full small, inside x xS,
            apart n top x xS (ne_of_mem_erase hx).symm]
          rfl
        · intro x hx y hy ne
          exact apart x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) ne
      · left
        have sub : S ⊆ range n := fun x hx => mem_range.mpr (by
          have := low x hx
          have : x ≠ n := fun e => top (e ▸ hx)
          omega)
        have le := card_le_card sub
        rw [card_range, card] at le
        rw [ite_eq_left le]
        exact ih (k + 1) avail S (by omega) (fun x hx => mem_range.mp (sub hx)) card inside apart

/-! Unpacking a class code: masks of thirteen bits, lowest first. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, c => if c = 0 then [] else c % 8192 :: unpack f (c / 8192)

/-! A binary table addressed by the bits of the index, lowest bit first. -/
inductive Tab where
  | leaf (code : ℕ) (data : List ℕ)
  | node (l r : Tab)

def Tab.get : Tab → ℕ → ℕ
  | .leaf c _, _ => c
  | .node l r, j => if j % 2 = 0 then l.get (j / 2) else r.get (j / 2)

def Tab.all (f : ℕ → List ℕ → Bool) : Tab → Bool
  | .leaf c d => f c d
  | .node l r => l.all f && r.all f

def Tab.Mem (c : ℕ) : Tab → Prop
  | .leaf c' _ => c = c'
  | .node l r => Tab.Mem c l ∨ Tab.Mem c r

theorem Tab.get_mem (t : Tab) (j : ℕ) : Tab.Mem (t.get j) t := by
  induction t generalizing j with
  | leaf c d => rfl
  | node l r ihl ihr =>
    unfold Tab.get
    split_ifs
    · exact Or.inl (ihl _)
    · exact Or.inr (ihr _)

theorem Tab.all_mem {f : ℕ → List ℕ → Bool} {t : Tab} (h : t.all f = true) {c : ℕ}
    (hc : Tab.Mem c t) : ∃ d, f c d = true := by
  induction t with
  | leaf c' d =>
    change c = c' at hc
    subst hc
    exact ⟨d, h⟩
  | node l r ihl ihr =>
    simp only [Tab.all, Bool.and_eq_true] at h
    rcases hc with hc | hc
    · exact ihl h.1 hc
    · exact ihr h.2 hc

end EFLOuter
