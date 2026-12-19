module
public import EFL13.M33Three.QuadNineTape
public import Mathlib.Data.Nat.Bitwise
/-!
# Snelle controle van de RUP-banden

`tape` doet hetzelfde als `Tape.block`, met een clausule als één getal (positieve literals in bit
0..127, negatieve in bit 128..255). `force` rekent een index eerst uit, zodat de kern een
opgezochte clausule maar één keer per band hoeft uit te rekenen. `sound` levert `block` op.
-/
@[expose] public section
namespace EFL13M33Three.FiveRup.FastTape
open Tape

noncomputable def force {α : Sort _} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {α : Sort _} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- vertaalt de keuzeboom `pick` naar `choose` -/
theorem node (j k x y : Nat) : (Bool.rec y x (Nat.ble (Nat.succ j) k) : Nat) = if j < k then x else y := by
  by_cases h : j < k
  · have : Nat.ble (Nat.succ j) k = true := Nat.ble_eq.mpr h
    rw [this, ite_eq_left h]
  · have : Nat.ble (Nat.succ j) k = false := Bool.eq_false_iff.mpr fun t => h (Nat.ble_eq.mp t)
    rw [this, ite_eq_right h]

noncomputable def word (pick : Nat → Nat) (j : Nat) : Nat :=
  force (Nat.shiftRight j 6) fun p => Nat.land (Nat.shiftRight (pick p) (Nat.shiftLeft (Nat.land j 63) 8)) 115792089237316195423570985008687907853269984665640564039457584007913129639935
noncomputable def move (c t x : Nat) (next : Nat → Nat → Bool) : Bool :=
  Bool.rec
    (Bool.rec
      (Bool.rec false (next (Nat.lor c (Nat.shiftRight x 128)) (Nat.shiftRight t 32))
        (Nat.beq x (Nat.shiftLeft (Nat.pow 2 (Nat.land (Nat.shiftRight t 1) 255)) 128)))
      (Bool.rec false (next (Nat.lor c (Nat.shiftLeft x 128)) (Nat.shiftRight t 32))
        (Nat.beq x (Nat.land (Nat.pow 2 (Nat.land (Nat.shiftRight t 1) 255)) 340282366920938463463374607431768211455)))
      (Nat.beq (Nat.land t 1) 1))
    (Nat.beq x 0) (Nat.beq (Nat.shiftRight t 32) 0)
noncomputable def scan (pick : Nat → Nat) (limit fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) (fun _ next c t => force (Nat.land (Nat.shiftRight t 9) 8388607) fun j =>
    Bool.rec false (move c t (Nat.xor (word pick j) (Nat.land (word pick j) c)) next) (Nat.ble (Nat.succ j) limit)) fuel
noncomputable def tape (pick : Nat → Nat) (fuel : Nat) (ts : List Nat) : Nat → Bool :=
  List.rec (fun _ => true) (fun t _ next i => Bool.rec false (next (Nat.succ i)) (scan pick i fuel (word pick i) t)) ts

theorem both {a b : Bool} (h : (Bool.rec false b a : Bool) = true) : a = true ∧ b = true := by
  cases a <;> simp_all

/-- elk literal van het getal `C` staat ook in de clausule `c` -/
def Below (C : Nat) (c : Clause) : Prop :=
  ∀ j, C.testBit j = true → (j < 128 ∧ c.1.testBit j = true) ∨ ∃ k, j = 128 + k ∧ c.2.testBit k = true

section
variable {pick : Nat → Nat}
theorem bit_word (j k : Nat) : (word pick j).testBit k =
    ((pick (j / 64)).testBit (256 * (j % 64) + k) && decide (k < 256)) := by
  rw [word, force_eq]
  change (((pick (j >>> 6)) >>> ((j &&& 63) <<< 8)) &&& (2^256-1)).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show j &&& 63 = j % 64 from Nat.and_two_pow_sub_one_eq_mod j 6,
    Nat.mul_comm (j % 64) (2^8)]
theorem bit_one (p j k : Nat) : (extract p j).1.testBit k = (p.testBit (256 * (j % 64) + k) && decide (k < 128)) := by
  change ((p >>> (256 * (j % 64))) &&& (2^128-1)).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
theorem bit_two (p j k : Nat) : (extract p j).2.testBit k = (p.testBit (256 * (j % 64) + (128 + k)) && decide (k < 128)) := by
  change (((p >>> (256 * (j % 64))) >>> 128) &&& (2^128-1)).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]

theorem word_below (j : Nat) : Below (word pick j) (extract (pick (j / 64)) j) := by
  intro k h
  rw [bit_word, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases s : k < 128
  · left; refine ⟨s, ?_⟩; rw [bit_one, h.1]; simp [s]
  · right; refine ⟨k - 128, by omega, ?_⟩
    rw [bit_two, show 128 + (k - 128) = k by omega, h.1]; simp; omega
theorem one_word {j k : Nat} (h : (extract (pick (j / 64)) j).1.testBit k = true) : k < 128 ∧ (word pick j).testBit k = true := by
  rw [bit_one, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩; rw [bit_word, h.1]; simp; omega
theorem two_word {j k : Nat} (h : (extract (pick (j / 64)) j).2.testBit k = true) : k < 128 ∧ (word pick j).testBit (128 + k) = true := by
  rw [bit_two, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩; rw [bit_word, h.1]; simp; omega

theorem sub_of {a b : Nat} (h : ∀ k, a.testBit k = true → b.testBit k = true) : sub a b = true := by
  refine beq_iff_eq.mpr (Nat.eq_of_testBit_eq fun k => ?_)
  rw [Nat.testBit_and]
  cases t : a.testBit k with
  | false => rfl
  | true => rw [h k t]; rfl

/-- wat `x` niet bevat, staat al in `C` -/
theorem rest {d C x k : Nat} (hx : d ^^^ (d &&& C) = x) (h : d.testBit k = true) : C.testBit k = true ∨ x.testBit k = true := by
  rw [← hx, Nat.testBit_xor, Nat.testBit_and, h]
  cases C.testBit k <;> simp
theorem from_word {d C x k : Nat} (hx : d ^^^ (d &&& C) = x) (h : x.testBit k = true) : d.testBit k = true := by
  rw [← hx, Nat.testBit_xor, Nat.testBit_and] at h
  cases t : d.testBit k <;> simp_all

theorem low_bit {C : Nat} {c : Clause} (b : Below C c) {k : Nat} (hk : k < 128) (h : C.testBit k = true) : c.1.testBit k = true := by
  rcases b k h with t | ⟨m, e, _⟩
  · exact t.2
  · omega
theorem high_bit {C : Nat} {c : Clause} (b : Below C c) {k : Nat} (h : C.testBit (128 + k) = true) : c.2.testBit k = true := by
  rcases b _ h with t | ⟨m, e, t⟩
  · omega
  · rwa [show k = m by omega]

theorem scan_read {limit : Nat} : ∀ (fuel C t : Nat) (c : Clause), Below C c → scan pick limit fuel C t = true →
    read (fun j => extract (pick (j / 64)) j) limit fuel c t = true := by
  intro fuel
  induction fuel with
  | zero => intro C t c _ h; cases h
  | succ fuel ih =>
    intro C t c b h
    change force ((t >>> 9) &&& 8388607) (fun j =>
      (Bool.rec false (move C t (Nat.xor (word pick j) (Nat.land (word pick j) C)) (scan pick limit fuel)) (Nat.ble (Nat.succ j) limit) : Bool)) = true at h
    rw [force_eq] at h
    obtain ⟨le, h⟩ := both h
    unfold EFL13M33Three.FiveRup.Tape.read
    generalize (t >>> 9) &&& 8388607 = j at *
    have le : j < limit := Nat.le_of_ble_eq_true le
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true le, ?_⟩
    generalize hx : Nat.xor (word pick j) (Nat.land (word pick j) C) = x at h
    have hx : word pick j ^^^ (word pick j &&& C) = x := hx
    unfold move at h
    by_cases r : t >>> 32 = 0
    · rw [show Nat.beq (Nat.shiftRight t 32) 0 = true from Nat.beq_eq.mpr r] at h
      rw [ite_eq_left (beq_iff_eq.mpr r)]
      have z : x = 0 := Nat.eq_of_beq_eq_true h
      have all {k} (q : (word pick j).testBit k = true) : C.testBit k = true :=
        (rest hx q).resolve_right (by rw [z]; simp)
      refine Bool.and_eq_true_iff.mpr ⟨sub_of fun k q => ?_, sub_of fun k q => ?_⟩
      · obtain ⟨s, q⟩ := one_word q
        exact low_bit b s (all q)
      · exact high_bit b (all (two_word q).2)
    · rw [show Nat.beq (Nat.shiftRight t 32) 0 = false from Bool.eq_false_iff.mpr fun q => r (Nat.eq_of_beq_eq_true q)] at h
      rw [ite_eq_right (fun q => r (beq_iff_eq.mp q))]
      have bi (i k : Nat) : (2^i).testBit k = true ↔ i = k := by rw [Nat.testBit_two_pow]; simp
      by_cases p : t &&& 1 = 1
      · rw [show Nat.beq (Nat.land t 1) 1 = true from Nat.beq_eq.mpr p] at h
        obtain ⟨e, h⟩ := both h
        have e : x = 2^((t >>> 1) &&& 255) &&& (2^128-1) := Nat.eq_of_beq_eq_true e
        generalize (t >>> 1) &&& 255 = i at *
        have xb {k} (q : x.testBit k = true) : i = k ∧ k < 128 := by
          rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, bi, decide_eq_true_eq] at q; exact q
        rw [show (t &&& 1 == 1) = true from beq_iff_eq.mpr p]
        refine Bool.and_eq_true_iff.mpr ⟨?_, ih _ _ _ ?_ h⟩
        · rw [step, ite_eq_left rfl]
          refine Bool.and_eq_true_iff.mpr ⟨sub_of fun k q => ?_, sub_of fun k q => ?_⟩
          · obtain ⟨s, q⟩ := one_word q
            rw [Nat.testBit_or, Bool.or_eq_true, bi]
            exact (rest hx q).imp (low_bit b s) fun q => (xb q).1
          · rcases rest hx (two_word q).2 with q | q
            · exact high_bit b q
            · have := (xb q).2; omega
        · rw [push, ite_eq_left rfl]
          intro k q
          have q := (Nat.testBit_or _ _ _).symm.trans q
          rcases Bool.or_eq_true_iff.mp q with q | q
          · rcases b k q with g | ⟨m, g, g'⟩
            · exact .inl g
            · refine .inr ⟨m, g, ?_⟩
              rw [Nat.testBit_or, g']; rfl
          · have q := (Nat.testBit_shiftLeft x).symm.trans q
            rw [Bool.and_eq_true, decide_eq_true_eq] at q
            refine .inr ⟨k - 128, by omega, ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true, bi]
            exact .inr (xb q.2).1
      · rw [show Nat.beq (Nat.land t 1) 1 = false from Bool.eq_false_iff.mpr fun q => p (Nat.eq_of_beq_eq_true q)] at h
        obtain ⟨e, h⟩ := both h
        have e : x = 2^((t >>> 1) &&& 255) <<< 128 := Nat.eq_of_beq_eq_true e
        generalize (t >>> 1) &&& 255 = i at *
        have xb {k} (q : x.testBit k = true) : k = 128 + i := by
          rw [e, Nat.testBit_shiftLeft, Bool.and_eq_true, bi, decide_eq_true_eq] at q; omega
        rw [show (t &&& 1 == 1) = false from beq_eq_false_iff_ne.mpr p]
        refine Bool.and_eq_true_iff.mpr ⟨?_, ih _ _ _ ?_ h⟩
        · rw [step, ite_eq_right (by decide)]
          refine Bool.and_eq_true_iff.mpr ⟨sub_of fun k q => ?_, sub_of fun k q => ?_⟩
          · obtain ⟨s, q⟩ := one_word q
            rcases rest hx q with q | q
            · exact low_bit b s q
            · have := xb q; omega
          · rw [Nat.testBit_or, Bool.or_eq_true, bi]
            refine (rest hx (two_word q).2).imp (high_bit b) fun q => ?_
            have := xb q; omega
        · rw [push, ite_eq_right (by decide)]
          intro k q
          have q := (Nat.testBit_or _ _ _).symm.trans q
          rcases Bool.or_eq_true_iff.mp q with q | q
          · rcases b k q with g | g
            · refine .inl ⟨g.1, ?_⟩
              rw [Nat.testBit_or, g.2]; rfl
            · exact .inr g
          · have q := (Nat.testBit_shiftRight x).symm.trans q
            have w := from_word hx q
            rw [bit_word, Bool.and_eq_true, decide_eq_true_eq] at w
            have := xb q
            refine .inl ⟨by omega, ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true, bi]; right; omega
end

/-- wie de snelle band doorstaat, doorstaat `block` -/
theorem sound {pick choose : Nat → Nat} {D : DB} {fuel : Nat} (hp : ∀ j, pick j = choose j)
    (hD : ∀ j, D j = extract (choose (j / 64)) j) {ts : List Nat} : ∀ {n : Nat}, tape pick fuel ts n = true → block D fuel n ts = true := by
  have e : D = fun j => extract (pick (j / 64)) j := funext fun j => by rw [hD, hp]
  subst e
  induction ts with
  | nil => intro n _; rfl
  | cons t ts ih =>
    intro n h
    obtain ⟨a, b⟩ := both h
    rw [block]
    exact Bool.and_eq_true_iff.mpr ⟨scan_read fuel _ t _ (word_below n) a, ih b⟩
end EFL13M33Three.FiveRup.FastTape
