module
public import EFL13.M33Three.WordSnel
public import EFL13.M33Three.WordTableTwoQuad99
public import EFL13.M33Three.PairDerivation
@[expose] public section
/-!
# Snelle controle van paarbewijzen

Hernoemen: alle lijnen staan naast elkaar in stroken van 16 bits en worden punt voor punt
tegelijk verplaatst. Vertakken: de te onderzoeken korte lijnen komen uit een doorsnede van
bitrijen over alle 8192 lijnen.
-/
namespace EFLSnel
open EFLPaintedLeaf EFLWordCover EFLPairDerivation EFL13M33Stars
noncomputable section

/-! ## Hernoemen -/
def punten : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]
def eenen : Nat := 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
/-- verplaats alle lijnen in `Z` (stroken van 16 bits) volgens de nibbles van `w` -/
def plaats (w Z : Nat) : Nat :=
  List.rec 0 (fun x _ r => Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight Z x) eenen)
    (Nat.land (Nat.shiftRight w (Nat.mul 4 x)) 15)) r) punten
def stapel (l : List Nat) : Nat := List.rec 0 (fun a _ r => Nat.lor (Nat.land a 8191) (Nat.shiftLeft r 16)) l
/-- de verzameling stroken van `A`, zoveel als `l` lang is -/
def leeg (l : List Nat) : Nat → Nat :=
  List.rec (fun _ => 0) (fun _ _ r A => Nat.lor (Nat.pow 2 (Nat.land A 65535)) (r (Nat.shiftRight A 16))) l
def verhuis (w : Nat) (src dst : List Nat) : Bool :=
  (fun A => Bool.rec false (Nat.beq (leeg src (Nat.shiftRight A 16)) (bits dst)) (Nat.beq (Nat.land A 65535) 8191))
    (plaats w (stapel (8191 :: src)))

theorem eenen_bit (t : Nat) : eenen.testBit t = decide (t < 1024 ∧ t % 16 = 0) := by
  rcases Nat.lt_or_ge t 1024 with h | h
  · have : ∀ t, t < 1024 → eenen.testBit t = decide (t < 1024 ∧ t % 16 = 0) := by decide +kernel
    exact this t h
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : eenen < 2^1024) (Nat.pow_le_pow_right (by decide) h))]
    exact (decide_eq_false (by omega)).symm

def nib (w x : Nat) : Nat := (w >>> (4*x)) &&& 15
theorem nib_lt (w x : Nat) : nib w x < 16 := Nat.lt_succ_of_le Nat.and_le_right

theorem plaats_bit (w Z i j : Nat) (hi : i < 64) (hj : j < 16) :
    (plaats w Z).testBit (16*i+j) = true ↔ ∃ x ∈ punten, Z.testBit (16*i+x) = true ∧ nib w x = j := by
  have gen : ∀ l : List Nat, (List.rec 0 (fun x _ r => Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight Z x) eenen)
      (Nat.land (Nat.shiftRight w (Nat.mul 4 x)) 15)) r) l : Nat).testBit (16*i+j) = true ↔
      ∃ x ∈ l, Z.testBit (16*i+x) = true ∧ nib w x = j := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      change ((((Z >>> x) &&& eenen) <<< nib w x) ||| _).testBit _ = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, eenen_bit]
      have n := nib_lt w x
      have key : (decide (16*i+j ≥ nib w x) && (Z.testBit (x+(16*i+j-nib w x)) &&
          decide (16*i+j-nib w x < 1024 ∧ (16*i+j-nib w x) % 16 = 0))) = true ↔ Z.testBit (16*i+x) = true ∧ nib w x = j := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨a, b, c, d⟩
          have e : nib w x = j := by omega
          refine ⟨?_, e⟩
          rwa [show x+(16*i+j-nib w x) = 16*i+x by omega] at b
        · rintro ⟨a, e⟩
          refine ⟨by omega, ?_, by omega, by omega⟩
          rwa [show x+(16*i+j-nib w x) = 16*i+x by omega]
      rw [key]; simp
  exact gen punten

theorem stapel_bit (l : List Nat) : ∀ i j, j < 16 → (stapel l).testBit (16*i+j) = ((l[i]?.getD 0) &&& 8191).testBit j := by
  induction l with
  | nil => intro i j _; change (0:Nat).testBit _ = _; simp
  | cons a l ih =>
    intro i j hj
    change ((a &&& 8191) ||| (stapel l <<< 16)).testBit _ = _
    have ha : a &&& 8191 < 2^13 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [show ¬ 16 ≤ j by omega]
    | succ i =>
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        show 16*(i+1)+j-16 = 16*i+j by omega, ih i j hj]
      simp [show 16 ≤ 16*(i+1)+j by omega]

theorem image_bit (w m j : Nat) : (image w m).testBit j = true ↔ ∃ x, x < 13 ∧ m.testBit x = true ∧ nib w x = j := by
  have gen : ∀ (l : List Nat) (acc : Nat), (l.foldl (fun acc x =>
      if m.testBit x then acc ||| mask ((w >>> (4*x)) &&& 15) else acc) acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ x ∈ l, m.testBit x = true ∧ nib w x = j := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases h : m.testBit x = true
      · rw [ite_eq_left h, Nat.testBit_or, mask, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
        simp [h, nib, or_assoc]
      · rw [ite_eq_right h]; simp [h]
  rw [image, gen]
  simp [points]

theorem strook (w : Nat) (l : List Nat) (i : Nat) (hi : i < 64) :
    (plaats w (stapel l) >>> (16*i)) &&& 65535 = image w (l[i]?.getD 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (65535:Nat) = 2^16-1 from rfl, Nat.testBit_two_pow_sub_one]
  rcases Nat.lt_or_ge j 16 with hj | hj
  · rw [decide_eq_true hj, Bool.and_true, Bool.eq_iff_iff, plaats_bit w _ i j hi hj, image_bit]
    have mp (x : Nat) : x ∈ punten ↔ x < 13 := by
      simp only [punten, List.mem_cons, List.not_mem_nil, or_false]; omega
    constructor
    · rintro ⟨x, hx, a, b⟩
      have hx := (mp x).mp hx
      rw [stapel_bit l i x (by omega), Nat.testBit_and, Bool.and_eq_true] at a
      exact ⟨x, hx, a.1, b⟩
    · rintro ⟨x, hx, a, b⟩
      refine ⟨x, (mp x).mpr hx, ?_, b⟩
      rw [stapel_bit l i x (by omega), Nat.testBit_and, a, show (8191:Nat) = 2^13-1 from rfl,
        Nat.testBit_two_pow_sub_one, decide_eq_true hx]; rfl
  · rw [decide_eq_false (by omega), Bool.and_false]
    symm
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨x, _, _, e⟩ := (image_bit w _ j).mp h
    have := nib_lt w x
    omega

theorem leeg_mem (f : Nat → Nat) (l : List Nat) : ∀ (A k : Nat),
    (∀ i, i < l.length → (A >>> (16*i)) &&& 65535 = f (k+i)) →
    ∀ t, (leeg l A).testBit t = true ↔ ∃ i, i < l.length ∧ f (k+i) = t := by
  induction l with
  | nil => intro A k _ t; change (0:Nat).testBit t = true ↔ _; simp
  | cons a l ih =>
    intro A k h t
    change (2^(A &&& 65535) ||| leeg l (A >>> 16)).testBit t = true ↔ _
    have h0 := h 0 (by simp)
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at h0
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, h0,
      ih (A >>> 16) (k+1) (fun i hi => by
        rw [← Nat.shiftRight_add, show 16+16*i = 16*(i+1) by omega, h (i+1) (by simp; omega)]
        rw [show k+(i+1) = k+1+i by omega])]
    constructor
    · rintro (e | ⟨i, hi, e⟩)
      · exact ⟨0, by simp, e⟩
      · exact ⟨i+1, by simp; omega, by rwa [show k+(i+1) = k+1+i by omega]⟩
    · rintro ⟨i, hi, e⟩
      cases i with
      | zero => exact Or.inl e
      | succ i => exact Or.inr ⟨i, by simpa using hi, by rwa [show k+1+i = k+(i+1) by omega]⟩

theorem hernoem {src dst : List Nat} (w : Nat)
    (ok : (Bool.rec false (verhuis w src dst) (Nat.ble (List.length src) 62) : Bool) = true) (h : Done dst) : Done src := by
  obtain ⟨len, ok⟩ := and3 ok
  have len := Nat.le_of_ble_eq_true len
  obtain ⟨perm, eq⟩ := and3 ok
  have perm := Nat.eq_of_beq_eq_true perm
  have eq := Nat.eq_of_beq_eq_true eq
  have s0 := strook w (8191 :: src) 0 (by decide)
  rw [Nat.mul_zero, Nat.shiftRight_zero] at s0
  have perm : image w 8191 = 8191 := s0.symm.trans perm
  have m := leeg_mem (fun i => image w ((8191 :: src)[i]?.getD 0)) src (plaats w (stapel (8191 :: src)) >>> 16) 1 (by
    intro i hi
    rw [← Nat.shiftRight_add, show 16+16*i = 16*(1+i) by omega]
    exact strook w (8191 :: src) (1+i) (by omega))
  have same (t : Nat) : t ∈ src.map (image w) ↔ t ∈ dst := by
    rw [← bits_mem t dst, ← eq]
    refine Iff.trans ?_ (m t).symm
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      refine ⟨i, hi, ?_⟩
      rw [show 1+i = i+1 by omega]; simp [hi]
    · rintro ⟨i, hi, e⟩
      refine ⟨src[i], List.getElem_mem hi, ?_⟩
      rw [show 1+i = i+1 by omega] at e
      simpa [hi] using e
  apply Done.rename w _ h
  simp only [moved, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨perm, List.all_eq_true.mpr fun x hx => List.contains_iff_mem.mpr ((same x).mp hx)⟩,
    List.all_eq_true.mpr fun x hx => List.contains_iff_mem.mpr ((same x).mpr hx)⟩

/-! ## Vertakken -/
/-- `A` is de bitrij van alle lijnen door punt `x` -/
def Vlak (x A : Nat) : Prop := x < 13 ∧ ∀ m, m < 8192 → m.testBit x = true → A.testBit m = true

theorem vlak_of {x A : Nat} (hx : x < 13)
    (h : (List.range 8192).all (fun m => !m.testBit x || A.testBit m) = true) : Vlak x A := by
  refine ⟨hx, fun m hm mx => ?_⟩
  have := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simpa [mx] using this

def a0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
theorem v0 : Vlak 0 a0 := vlak_of (by decide) (by decide +kernel)
def a1 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
theorem v1 : Vlak 1 a1 := vlak_of (by decide) (by decide +kernel)
def a2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
theorem v2 : Vlak 2 a2 := vlak_of (by decide) (by decide +kernel)
def a3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
theorem v3 : Vlak 3 a3 := vlak_of (by decide) (by decide +kernel)
def a4 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
theorem v4 : Vlak 4 a4 := vlak_of (by decide) (by decide +kernel)
def a5 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
theorem v5 : Vlak 5 a5 := vlak_of (by decide) (by decide +kernel)
def a6 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
theorem v6 : Vlak 6 a6 := vlak_of (by decide) (by decide +kernel)
def a7 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
theorem v7 : Vlak 7 a7 := vlak_of (by decide) (by decide +kernel)
def a8 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
theorem v8 : Vlak 8 a8 := vlak_of (by decide) (by decide +kernel)
def a9 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem v9 : Vlak 9 a9 := vlak_of (by decide) (by decide +kernel)
def a10 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem v10 : Vlak 10 a10 := vlak_of (by decide) (by decide +kernel)
def a11 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem v11 : Vlak 11 a11 := vlak_of (by decide) (by decide +kernel)
def a12 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem v12 : Vlak 12 a12 := vlak_of (by decide) (by decide +kernel)


def tak (x y A B u b : Nat) (ms ls : List Nat) : Bool :=
  Bool.rec (Bool.rec false (Bool.rec false
    ((fun T => Nat.beq (Nat.land T (Nat.lor b (bits ls))) T) (Nat.land u (Nat.land A B)))
    (Nat.beq (Nat.land (bits ms) (Nat.land A B)) 0))
    (Nat.beq (Nat.shiftRight (bits ms) 8192) 0)) false (Nat.beq x y)

theorem short_lt {a : Nat} (h : a ∈ shorts) : a < 8192 := by
  have : (shorts.all fun a => decide (a < 8192)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp this a h)

theorem tak_sound {x y A B b : Nat} {ms ls : List Nat} (ex : Excludes ms b) (ha : Vlak x A) (hb : Vlak y B)
    (h : tak x y A B EFLMaskTable.allShortBits b ms ls = true) : branches ms x y ls = true := by
  have ne : x ≠ y := by
    rintro rfl
    have e : Nat.beq x x = true := Nat.beq_refl x
    unfold tak at h; rw [e] at h; cases h
  have nb : Nat.beq x y = false := by
    cases e : Nat.beq x y with
    | true => exact (ne (Nat.eq_of_beq_eq_true e)).elim
    | false => rfl
  unfold tak at h; rw [nb] at h
  obtain ⟨h1, h⟩ := and3 h
  obtain ⟨h2, h3⟩ := and3 h
  have small : ∀ m ∈ ms, m < 8192 := by
    intro m hm
    rcases Nat.lt_or_ge m 8192 with ok | no
    · exact ok
    have := (bits_mem m ms).mpr hm
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (shr_zero h1) (Nat.pow_le_pow_right (by decide) (by omega)))] at this
    cases this
  simp only [branches, bounded, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨ha.1, hb.1, ne⟩, List.all_eq_true.mpr fun m hm => decide_eq_true (small m hm)⟩, List.all_eq_true.mpr ?_⟩
  intro a mem
  by_cases ax : a.testBit x = true
  · by_cases ay : a.testBit y = true
    · have both (l : a < 8192) : (Nat.land A B).testBit a = true := by
        change (A &&& B).testBit a = true
        rw [Nat.testBit_and, ha.2 a l ax, hb.2 a l ay]; rfl
      rcases List.mem_append.mp mem with hm | hs
      · have z := congrArg (·.testBit a) (Nat.eq_of_beq_eq_true h2)
        change (bits ms &&& Nat.land A B).testBit a = (0:Nat).testBit a at z
        rw [Nat.testBit_and, (bits_mem a ms).mpr hm, both (small a hm), Nat.zero_testBit] at z
        cases z
      · have u := List.all_eq_true.mp EFLMaskTable.all_short a hs
        have t : (Nat.land EFLMaskTable.allShortBits (Nat.land A B)).testBit a = true := by
          change (EFLMaskTable.allShortBits &&& Nat.land A B).testBit a = true
          rw [Nat.testBit_and, u, both (short_lt hs)]; rfl
        have z := congrArg (·.testBit a) (Nat.eq_of_beq_eq_true h3)
        change (Nat.land EFLMaskTable.allShortBits (Nat.land A B) &&& (b ||| bits ls)).testBit a = _ at z
        rw [Nat.testBit_and, t, Nat.testBit_or, Bool.true_and, Bool.or_eq_true] at z
        rcases z with z | z
        · simp [ex a hs z]
        · simp [(bits_mem a ls).mp z]
    · simp [ay]
  · simp [ax]

theorem vertak {x y A B b : Nat} {ms ls : List Nat} (ex : Excludes ms b) (ha : Vlak x A) (hb : Vlak y B)
    (h : tak x y A B EFLMaskTable.allShortBits b ms ls = true) (each : ∀ a ∈ ls, Done (a :: ms)) : Done ms :=
  Done.branch x y ls (tak_sound ex ha hb h) each

theorem blad_done {ms : List Nat} {b : Nat} (ex : Excludes ms b) (gs : List (List Nat)) (p : Nat)
    (ok : blad ms gs p b EFLMaskTable.allShortBits = true) : Done ms :=
  Done.leaf (blad_fast ok).1 (accepts_of_fast EFLMaskTable.all_short ex (blad_fast ok).2)

theorem klaar {ms : List Nat} : ∀ a ∈ ([] : List Nat), Done (a :: ms) := by simp
theorem volgende {ms : List Nat} {a : Nat} {ls : List Nat} (ok : Done (a :: ms))
    (rest : ∀ b ∈ ls, Done (b :: ms)) : ∀ b ∈ a :: ls, Done (b :: ms) := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl|h
  · exact ok
  · exact rest b h

end
end EFLSnel
