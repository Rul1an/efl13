module
public import EFL13.Decode
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
/-!
# Snelle bewerkingen op maskers van dertien punten

Alles staat in kale `Nat`-functies en recursoren, zodat de kern geen `Finset` hoeft uit te rekenen.
-/
@[expose] public section
namespace EFLQuick
open EFLMask

/-- alle elementen voldoen -/
noncomputable def allL {Y : Type} (p : Y → Bool) (l : List Y) : Bool :=
  List.rec true (fun a _ r => Bool.rec false r (p a)) l
/-- een element voldoet -/
noncomputable def anyL {Y : Type} (p : Y → Bool) (l : List Y) : Bool :=
  List.rec false (fun a _ r => Bool.rec r true (p a)) l
/-- aantal elementen dat voldoet -/
noncomputable def cntL {Y : Type} (p : Y → Bool) (l : List Y) : Nat :=
  List.rec 0 (fun a _ r => Bool.rec r (Nat.add r 1) (p a)) l

theorem allL_iff {Y : Type} (p : Y → Bool) (l : List Y) : allL p l = true ↔ ∀ y ∈ l, p y = true := by
  induction l with
  | nil => simp [allL]
  | cons a l ih =>
    change (Bool.rec false (allL p l) (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

theorem anyL_iff {Y : Type} (p : Y → Bool) (l : List Y) : anyL p l = true ↔ ∃ y ∈ l, p y = true := by
  induction l with
  | nil => simp [anyL]
  | cons a l ih =>
    change (Bool.rec (anyL p l) true (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

theorem cntL_cons {Y : Type} (p : Y → Bool) (a : Y) (l : List Y) :
    cntL p (a :: l) = cntL p l + if p a = true then 1 else 0 := by
  change (Bool.rec (cntL p l) (cntL p l + 1) (p a) : Nat) = _
  cases p a <;> rfl

theorem and_rec {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by
  cases b <;> simp_all
theorem or_rec {a b : Bool} (h : (Bool.rec a true b : Bool) = true) : b = true ∨ a = true := by
  cases b <;> simp_all
theorem not_rec {b : Bool} (h : (Bool.rec true false b : Bool) = true) : b = false := by
  cases b <;> simp_all

theorem pw_mem {Y : Type} {R : Y → Y → Prop} (sym : ∀ a b, R a b → R b a) {l : List Y} (h : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨p, q⟩ := List.pairwise_cons.mp h
    intro a ha b hb ne
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact absurd (ea.trans eb.symm) ne
    · exact ea ▸ p b hb
    · exact eb ▸ sym _ _ (p a ha)
    · exact ih q a ha b hb ne

/-- aantal bits van een getal onder `2^16` -/
noncomputable def pc (m : Nat) : Nat :=
  (fun a => (fun b => (fun c => Nat.land (Nat.add c (Nat.shiftRight c 8)) 31)
      (Nat.land (Nat.add b (Nat.shiftRight b 4)) 3855))
    (Nat.add (Nat.land a 13107) (Nat.land (Nat.shiftRight a 2) 13107)))
  (Nat.sub m (Nat.land (Nat.shiftRight m 1) 21845))

noncomputable def upTo (p : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun m r => Bool.rec false r (p m)) n
theorem upTo_iff (p : Nat → Bool) : ∀ n, upTo p n = true → ∀ m < n, p m = true := by
  intro n
  induction n with
  | zero => intro _ m h; omega
  | succ n ih =>
    intro ok m hm
    obtain ⟨a, b⟩ := and_rec ok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
    · exact ih b m h
    · exact a
private noncomputable def halves (m : Nat) : Bool := Nat.beq (pc m) (Nat.add (pc (Nat.shiftRight m 1)) (Nat.land m 1))
private theorem scanned : upTo (fun a => upTo (fun b => halves (Nat.add (Nat.mul 64 a) b)) 64) 128 = true := by decide +kernel

private theorem pc_step (m : Nat) (h : m < 8192) : pc m = pc (m / 2) + m % 2 := by
  have e := Nat.eq_of_beq_eq_true (upTo_iff _ _ (upTo_iff _ _ scanned (m/64) (by omega)) (m%64) (by omega))
  change pc (64*(m/64)+m%64) = pc ((64*(m/64)+m%64) >>> 1) + ((64*(m/64)+m%64) &&& 1) at e
  rwa [Nat.div_add_mod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.pow_one] at e

theorem card_decode_lt (n : Nat) : ∀ m, n ≤ 13 → m < 2^n → (decode n m).card = pc m := by
  induction n with
  | zero =>
    intro m _ h
    obtain rfl : m = 0 := by simpa using h
    have z : pc 0 = 0 := by decide +kernel
    rw [z]; simp [decode]
  | succ n ih =>
    intro m hn hm
    have b : m < 8192 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by decide) hn)
    have half : m / 2 < 2^n := by rw [Nat.pow_succ] at hm; omega
    rw [pc_step m b, ← ih (m/2) (by omega) half, decode, Fin.card_filter_univ_succ, decode]
    have z : m.testBit (0 : Fin (n+1)).val = decide (m % 2 = 1) := by simp [Nat.testBit_zero]
    have s : (fun i : Fin n => m.testBit (i.succ).val = true) = fun i : Fin n => (m/2).testBit i.val = true := by
      funext i; simp [Nat.testBit_succ]
    rw [z]
    simp only [Fin.val_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

theorem card_decode {m : Nat} (h : m < 8192) : (decode 13 m).card = pc m :=
  card_decode_lt 13 m (le_refl _) h

theorem decode_inj {a b : Nat} (ha : a < 8192) (hb : b < 8192) (h : decode 13 a = decode 13 b) : a = b := by
  have := congrArg mask h
  rwa [mask_decode (n := 13) ha, mask_decode (n := 13) hb] at this

theorem mem_decode {n m : Nat} {x : Fin n} : x ∈ decode n m ↔ m.testBit x.val = true := by simp [decode]

theorem decode_land (n a b : Nat) : decode n (a &&& b) = decode n a ∩ decode n b := by
  ext x; simp [mem_decode, Nat.testBit_and]

theorem decode_empty {n m : Nat} (h : m < 2^n) : decode n m = ∅ ↔ m = 0 := by
  constructor
  · intro e
    rw [← mask_decode h, e]; simp [mask]
  · rintro rfl; ext x; simp [mem_decode]

theorem disjoint_decode {n a b : Nat} (ha : a < 2^n) : Disjoint (decode n a) (decode n b) ↔ a &&& b = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← decode_land, decode_empty (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

theorem subset_decode {n a b : Nat} (h : a &&& b = a) : decode n a ⊆ decode n b := by
  intro x hx
  rw [← h, decode_land] at hx
  exact (Finset.mem_inter.mp hx).2

/-- masker van twee punten -/
noncomputable def two (x y : Nat) : Nat := Nat.lor (Nat.pow 2 x) (Nat.pow 2 y)
theorem decode_two (x y : Fin 13) : decode 13 (two x.val y.val) = {x, y} := by
  ext z
  change z ∈ decode 13 (2^x.val ||| 2^y.val) ↔ _
  rw [mem_decode, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  exact or_congr eq_comm eq_comm
theorem two_lt (x y : Fin 13) : two x.val y.val < 8192 := by
  change 2^x.val ||| 2^y.val < 2^13
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) (Nat.pow_lt_pow_right (by decide) y.isLt)
/-- verzameling van alle maskers als een getal met een bit per masker -/
noncomputable def bag (l : List Nat) : Nat := List.rec 0 (fun m _ r => Nat.lor (Nat.pow 2 m) r) l
noncomputable def has (B m : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight B m) 1) 1
/-- per kleur staat in een strook van 13 bits welke punten al bezet zijn -/
noncomputable def lay (rows : List (Nat × Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun a _ r acc => Bool.rec false
    (r (Nat.lor acc (Nat.shiftLeft a.1 (Nat.mul 13 a.2))))
    (Nat.beq (Nat.land (Nat.shiftRight acc (Nat.mul 13 a.2)) a.1) 0)) rows

theorem has_iff (B m : Nat) : has B m = true ↔ B.testBit m = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change Nat.beq ((B >>> m) &&& 1) 1 = true ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩
theorem bag_iff (l : List Nat) (m : Nat) : has (bag l) m = true ↔ m ∈ l := by
  rw [has_iff]
  induction l with
  | nil => simp [bag]
  | cons a l ih =>
    change (2^a ||| bag l).testBit m = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
    refine (or_congr Iff.rfl ih).trans ?_
    simp [eq_comm]

/-- wat al bezet is, raakt geen latere lijn van dezelfde kleur -/
theorem lay_ok (R : List (Nat × Nat)) (small : ∀ r ∈ R, r.1 < 2^13) : ∀ acc, lay R acc = true →
    (∀ r ∈ R, (acc >>> (13*r.2)) &&& r.1 = 0) ∧ R.Pairwise (fun r t => r.2 = t.2 → r.1 &&& t.1 = 0) := by
  induction R with
  | nil => intro _ _; simp
  | cons a R ih =>
    intro acc h
    obtain ⟨p, q⟩ := and_rec h
    have p : (acc >>> (13*a.2)) &&& a.1 = 0 := Nat.eq_of_beq_eq_true p
    obtain ⟨u, v⟩ := ih (fun r hr => small r (by simp [hr])) _ q
    have u : ∀ r ∈ R, ((acc ||| (a.1 <<< (13*a.2))) >>> (13*r.2)) &&& r.1 = 0 := u
    have split : ∀ r ∈ R, (acc >>> (13*r.2)) &&& r.1 = 0 ∧ ((a.1 <<< (13*a.2)) >>> (13*r.2)) &&& r.1 = 0 := by
      intro r hr
      have := u r hr
      rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at this
      exact Nat.or_eq_zero_iff.mp this
    refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun t ht e => ?_, v⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact p
      · exact (split r hr).1
    · have := (split t ht).2
      rwa [← e, Nat.shiftLeft_shiftRight] at this

end EFLQuick
