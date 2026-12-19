module
public import EFL13.LaneWords
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.IntervalCases
/-!
# Gereedschap voor snelle controles

Kale lussen over lijsten en over de bits van een getal, en "laagste bit wissen" in alle stroken tegelijk.
-/
@[expose] public section
namespace EFLQuick
open EFLLanes

noncomputable def all {Y : Type} (p : Y → Bool) (l : List Y) : Bool := List.rec true (fun a _ r => Bool.rec false r (p a)) l
theorem all_iff {Y : Type} {p : Y → Bool} {l : List Y} : all p l = true ↔ ∀ y ∈ l, p y = true := by
  induction l with
  | nil => simp [show all p [] = true from rfl]
  | cons a l ih =>
    change (Bool.rec false (all p l) (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

noncomputable def any {Y : Type} (p : Y → Bool) (l : List Y) : Bool := List.rec false (fun a _ r => Bool.rec r true (p a)) l
theorem any_iff {Y : Type} {p : Y → Bool} {l : List Y} : any p l = true ↔ ∃ y ∈ l, p y = true := by
  induction l with
  | nil => simp [show any p [] = false from rfl]
  | cons a l ih =>
    change (Bool.rec (any p l) true (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

/-- `a` en dan `b`; `b` wordt pas bekeken als `a` klopt -/
noncomputable def both (a b : Bool) : Bool := Bool.rec false b a
theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by cases a <;> simp [both]

noncomputable def orAll {Y : Type} (f : Y → Nat) (l : List Y) : Nat := List.rec 0 (fun a _ r => Nat.lor (f a) r) l
theorem orAll_bit {Y : Type} (f : Y → Nat) (l : List Y) (j : Nat) :
    (orAll f l).testBit j = true ↔ ∃ y ∈ l, (f y).testBit j = true := by
  induction l with
  | nil => simp [show orAll f [] = 0 from rfl]
  | cons y l ih =>
    change (f y ||| orAll f l).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp

/-- reken alle waarden uit en geef ze als lijst van letterlijke getallen door -/
noncomputable def mapF {Y α : Type} (f : Y → Nat) (l : List Y) : (List Nat → α) → α :=
  List.rec (fun k => k []) (fun a _ r k => force (f a) fun x => r fun t => k (x :: t)) l
theorem mapF_eq {Y α : Type} (f : Y → Nat) (l : List Y) : ∀ k : List Nat → α, mapF f l k = k (l.map f) := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih =>
    intro k
    change force (f a) (fun x => mapF f l fun t => k (x :: t)) = _
    rw [force_eq, ih]; rfl

noncomputable def loopFrom {α : Type} (g : Nat → α → α) (f : Nat) : Nat → Nat → α → α :=
  Nat.rec (fun _ _ t => t) (fun _ r i s t => force s fun s =>
    Bool.rec (r (Nat.succ i) (Nat.shiftRight s 1) (Bool.rec (g i t) t (Nat.beq (Nat.land s 1) 0))) t (Nat.beq s 0)) f

/-- loop de bits van `s` af, van laag naar hoog; stopt zodra er niets over is -/
noncomputable def loop {α : Type} (g : Nat → α → α) (f s : Nat) (t : α) : α := loopFrom g f 0 s t

theorem low_zero {s : Nat} : Nat.beq (Nat.land s 1) 0 = !s.testBit 0 := by
  change Nat.beq (s &&& 1) 0 = _
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h] <;> rfl
theorem loopFrom_step {α : Type} (g : Nat → α → α) (f i s : Nat) (t : α) (pos : s ≠ 0) :
    loopFrom g (f+1) i s t = loopFrom g f (i+1) (s >>> 1) (if s.testBit 0 then g i t else t) := by
  change force s (fun s => (Bool.rec (loopFrom g f (Nat.succ i) (Nat.shiftRight s 1) (Bool.rec (g i t) t (Nat.beq (Nat.land s 1) 0))) t (Nat.beq s 0) : α)) = _
  rw [force_eq]
  have : Nat.beq s 0 = false := by cases s with | zero => exact absurd rfl pos | succ s => rfl
  rw [this, low_zero]
  cases s.testBit 0 <;> rfl
theorem loopFrom_zero {α : Type} (g : Nat → α → α) (f i : Nat) (t : α) : loopFrom g f i 0 t = t := by cases f <;> rfl
theorem half_lt {s f : Nat} (h : s < 2^(f+1)) : s >>> 1 < 2^f := by rw [Nat.shiftRight_eq_div_pow]; rw [Nat.pow_succ] at h; omega
theorem half_bit (s j : Nat) : (s >>> 1).testBit j = s.testBit (j+1) := by rw [Nat.testBit_shiftRight, Nat.add_comm]

/-- een eigenschap die elke ronde in stand houdt en die elk bit afdwingt -/
theorem loopFrom_spec {α : Type} (g : Nat → α → α) (P : α → Prop) (Q : Nat → Prop)
    (hP : ∀ j t, P (g j t) → P t ∧ Q j) :
    ∀ f i s t, s < 2^f → P (loopFrom g f i s t) → P t ∧ ∀ j, s.testBit j = true → Q (i+j) := by
  intro f
  induction f with
  | zero => intro i s t hs h; rw [show s = 0 by simpa using hs]; exact ⟨h, by simp⟩
  | succ f ih =>
    intro i s t hs h
    by_cases pos : s = 0
    · subst pos; rw [loopFrom_zero] at h; exact ⟨h, by simp⟩
    · rw [loopFrom_step g f i s t pos] at h
      obtain ⟨p, q⟩ := ih _ _ _ (half_lt hs) h
      have p' : P t ∧ (s.testBit 0 = true → Q i) := by
        cases b : s.testBit 0 with
        | true => rw [b] at p; exact ⟨(hP _ _ p).1, fun _ => (hP _ _ p).2⟩
        | false => rw [b] at p; exact ⟨p, by simp⟩
      refine ⟨p'.1, fun j hj => ?_⟩
      cases j with
      | zero => exact p'.2 hj
      | succ j => rw [show i+(j+1) = i+1+j by omega]; exact q j (by rw [half_bit]; exact hj)
theorem loop_spec {α : Type} (g : Nat → α → α) (P : α → Prop) (Q : Nat → Prop)
    (hP : ∀ j t, P (g j t) → P t ∧ Q j) (f s : Nat) (t : α) (hs : s < 2^f) (h : P (loop g f s t)) :
    P t ∧ ∀ j, s.testBit j = true → Q j := by
  obtain ⟨a, b⟩ := loopFrom_spec g P Q hP f 0 s t hs h
  exact ⟨a, fun j hj => by have := b j hj; rwa [Nat.zero_add] at this⟩

/-- de vereniging van `g j` over de bits `j` van `s` -/
noncomputable def orBits (g : Nat → Nat) (f s : Nat) : Nat := loop (fun j t => Nat.lor (g j) t) f s 0
theorem loopFrom_or (g : Nat → Nat) (m : Nat) : ∀ f i s t, s < 2^f → ((loopFrom (fun j t => Nat.lor (g j) t) f i s t).testBit m = true ↔
    t.testBit m = true ∨ ∃ j, s.testBit j = true ∧ (g (i+j)).testBit m = true) := by
  intro f
  induction f with
  | zero => intro i s t hs; rw [show s = 0 by simpa using hs, loopFrom_zero]; simp
  | succ f ih =>
    intro i s t hs
    by_cases pos : s = 0
    · subst pos; rw [loopFrom_zero]; simp
    · rw [loopFrom_step _ f i s t pos, ih _ _ _ (half_lt hs)]
      have e : (if s.testBit 0 = true then Nat.lor (g i) t else t).testBit m = true ↔
          t.testBit m = true ∨ (s.testBit 0 = true ∧ (g i).testBit m = true) := by
        cases s.testBit 0 with
        | true =>
          change (g i ||| t).testBit m = true ↔ _
          rw [Nat.testBit_or, Bool.or_eq_true]; simp [or_comm]
        | false => simp
      rw [e]
      constructor
      · rintro ((h | ⟨b, h⟩) | ⟨j, p, q⟩)
        · exact .inl h
        · exact .inr ⟨0, b, h⟩
        · exact .inr ⟨j+1, by rw [half_bit] at p; exact p, by rwa [show i+(j+1) = i+1+j by omega]⟩
      · rintro (h | ⟨j, p, q⟩)
        · exact .inl (.inl h)
        · cases j with
          | zero => exact .inl (.inr ⟨p, q⟩)
          | succ j => exact .inr ⟨j, by rw [half_bit]; exact p, by rwa [show i+1+j = i+(j+1) by omega]⟩
theorem loop_or (g : Nat → Nat) (i f s t : Nat) (hs : s < 2^f) : (loop (fun j t => Nat.lor (g j) t) f s t).testBit i = true ↔
    t.testBit i = true ∨ ∃ j, s.testBit j = true ∧ (g j).testBit i = true := by
  have := loopFrom_or g i f 0 s t hs
  simp only [Nat.zero_add] at this
  exact this
theorem orBits_bit {g : Nat → Nat} {f s : Nat} (hs : s < 2^f) (i : Nat) :
    (orBits g f s).testBit i = true ↔ ∃ j, s.testBit j = true ∧ (g j).testBit i = true := by
  rw [orBits, loop_or g i f s 0 hs]; simp

/-- `q j` voor elk bit `j` van `s` -/
noncomputable def loopAll (q : Nat → Bool) (f s : Nat) : Bool := loop (fun m t => Bool.rec false t (q m)) f s true
theorem loopAll_ok {q : Nat → Bool} {f s : Nat} (hs : s < 2^f) (h : loopAll q f s = true) : ∀ j, s.testBit j = true → q j = true := by
  let g : Nat → Bool → Bool := fun m t => Bool.rec false t (q m)
  have hg : ∀ j t, g j t = true → t = true ∧ q j = true := by
    intro j t h
    change (Bool.rec false t (q j) : Bool) = true at h
    cases c : q j with
    | false => rw [c] at h; cases h
    | true => rw [c] at h; exact ⟨h, rfl⟩
  exact (loop_spec g (· = true) (fun m => q m = true) hg f s true hs h).2

theorem pairwise_all {Y : Type} {R : Y → Y → Prop} (sym : ∀ a b, R a b → R b a) : ∀ {l : List Y}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, h, _, _, _ => by cases h
  | x :: l, h, a, ha, b, hb, ne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl ne
      · exact h1 b hb
    · rcases List.mem_cons.mp hb with hb | hb
      · subst hb; exact sym _ _ (h1 a (by assumption))
      · exact pairwise_all sym h2 a ha b hb ne

/-! Het laagste bit wissen. -/
theorem clear_bit {p k : Nat} : (p &&& (p-1)).testBit k = true ↔ p.testBit k = true ∧ ∃ i < k, p.testBit i = true := by
  induction k generalizing p with
  | zero =>
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_zero, Nat.testBit_zero, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · omega
    · rintro ⟨_, i, hi, _⟩; omega
  | succ k ih =>
    rw [Nat.testBit_and, Bool.and_eq_true]
    by_cases odd : p % 2 = 1
    · have e : (p-1) / 2 = p / 2 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e]
      exact ⟨fun h => ⟨h.1, 0, Nat.succ_pos _, Nat.mod_two_eq_one_iff_testBit_zero.mp odd⟩, fun h => ⟨h.1, h.1⟩⟩
    · have e : (p-1) / 2 = p / 2 - 1 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e]
      have := ih (p := p/2)
      rw [Nat.testBit_and, Bool.and_eq_true] at this
      rw [this]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨i, hi, h⟩; exact ⟨i+1, by omega, by rwa [Nat.testBit_succ]⟩
      · rintro ⟨i, hi, h⟩
        cases i with
        | zero => rw [Nat.testBit_zero, decide_eq_true_eq] at h; exact absurd h odd
        | succ i => exact ⟨i, by omega, by rwa [Nat.testBit_succ] at h⟩

/-- `n` keer het laagste bit wissen -/
def clears : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => let y := clears n x; y &&& (y-1)
theorem clears_bit : ∀ (n x j : Nat), (clears n x).testBit j = true →
    x.testBit j = true ∧ ∃ l : List Nat, l.length = n ∧ l.Nodup ∧ ∀ i ∈ l, i < j ∧ x.testBit i = true
  | 0, x, j, h => ⟨h, [], rfl, List.nodup_nil, by simp⟩
  | n+1, x, j, h => by
    obtain ⟨a, i, hi, b⟩ := clear_bit.mp h
    obtain ⟨c, l, len, nd, p⟩ := clears_bit n x i b
    refine ⟨(clears_bit n x j a).1, i :: l, by simp [len], List.nodup_cons.mpr ⟨fun m => ?_, nd⟩, ?_⟩
    · have := (p i m).1; omega
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨hi, c⟩
      · exact ⟨by have := (p k hk).1; omega, (p k hk).2⟩
/-- na `n` keer wissen blijft er iets over: er zijn minstens `n+1` bits -/
theorem clears_many {n x : Nat} (h : clears n x ≠ 0) :
    ∃ l : List Nat, l.length = n+1 ∧ l.Nodup ∧ ∀ i ∈ l, x.testBit i = true := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  obtain ⟨a, l, len, nd, p⟩ := clears_bit n x j hj
  refine ⟨j :: l, by simp [len], List.nodup_cons.mpr ⟨fun m => ?_, nd⟩, ?_⟩
  · have := (p j m).1; omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact a
    · exact (p i hi).2
theorem clear_one {x i j : Nat} (h : x &&& (x-1) = 0) (hi : x.testBit i = true) (hj : x.testBit j = true) : i = j := by
  have key {i j : Nat} (hi : x.testBit i = true) (hj : x.testBit j = true) : ¬ i < j := by
    intro lt
    have := clear_bit.mpr ⟨hj, i, lt, hi⟩
    rw [h] at this; simp at this
  have a := key hi hj
  have b := key hj hi
  omega

/-! Hetzelfde in alle stroken tegelijk. `o` is de rij enen, `H` de rij `2^h`, strookbreedte `h+1`. -/
noncomputable def clr (o H x : Nat) : Nat := Nat.land (Nat.sub (Nat.lor x H) o) x
/-- `H` in elke strook die niet nul is -/
noncomputable def live (o H x : Nat) : Nat := Nat.land (Nat.sub (Nat.lor x H) o) H

theorem lor_top {h x : Nat} (hx : x < 2^h) : x ||| 2^h = 2^h + x := by
  have := Nat.two_pow_add_eq_or_of_lt hx 1
  rw [Nat.mul_one] at this
  rw [this, Nat.or_comm]

variable {X : Type} {l : List X} {h W : Nat}
theorem is_clr {o H x : Nat} {f : X → Nat} (ho : Is (h+1) l o (fun _ => 1)) (hH : Is (h+1) l H (fun _ => 2^h))
    (hx : Is (h+1) l x f) (b : ∀ i ∈ l, f i < 2^h) : Is (h+1) l (clr o H x) (fun i => f i &&& (f i - 1)) := by
  have a := ((hx.lor hH).sub ho (fun i hi => by rw [lor_top (b i hi)]; have := Nat.two_pow_pos h; omega)).land hx
  refine ⟨a.1.trans (pk_congr fun i hi => ?_), fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hx.2 i hi)⟩
  have hb := b i hi
  rw [lor_top hb]
  rcases Nat.eq_zero_or_pos (f i) with z | z
  · rw [z]; simp
  · rw [show 2^h + f i - 1 = 2^h * 1 + (f i - 1) by omega]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (show f i - 1 < 2^h by omega)]
    by_cases hj : j < h
    · simp only [hj, ite_true]; rw [Bool.and_comm]
    · have : (f i).testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
theorem clr_lt {f : X → Nat} (b : ∀ i ∈ l, f i < 2^h) : ∀ i ∈ l, f i &&& (f i - 1) < 2^h :=
  fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (b i hi)

theorem is_live {o H x R : Nat} {f : X → Nat} {g : X → Bool} (ho : Is (h+1) l o (fun _ => 1)) (hH : Is (h+1) l H (fun _ => 2^h))
    (hx : Is (h+1) l x f) (b : ∀ i ∈ l, f i < 2^h) (hR : Is (h+1) l R (fun i => if g i then 2^h else 0))
    (ok : Nat.land (live o H x) R = R) : ∀ i ∈ l, g i = true → f i ≠ 0 := by
  have a := (((hx.lor hH).sub ho (fun i hi => by rw [lor_top (b i hi)]; have := Nat.two_pow_pos h; omega)).land hH).land hR
  intro i hi gi z
  have e := a.eq hR ok i hi
  simp only [gi, ite_true, z] at e
  have t := congrArg (fun n : Nat => n.testBit h) e
  have p : (0 ||| 2^h) - 1 < 2^h := by rw [Nat.zero_or]; exact Nat.sub_lt (Nat.two_pow_pos h) (by decide)
  simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.testBit_lt_two_pow p] at t
  simp at t
theorem is_live_all {o H x : Nat} {f : X → Nat} (ho : Is (h+1) l o (fun _ => 1)) (hH : Is (h+1) l H (fun _ => 2^h))
    (hx : Is (h+1) l x f) (b : ∀ i ∈ l, f i < 2^h) (ok : live o H x = H) : ∀ i ∈ l, f i ≠ 0 := by
  have hR : Is (h+1) l H (fun i => if (fun _ : X => true) i then 2^h else 0) := by simpa using hH
  refine fun i hi => is_live ho hH hx b hR ?_ i hi rfl
  rw [ok]; exact Nat.and_self H

theorem is_top {o : Nat} (ho : Is (h+1) l o (fun _ => 1)) : Is (h+1) l (Nat.shiftLeft o h) (fun _ => 2^h) := by
  have := ho.shl h (fun _ _ => by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self h))
  simpa using this
theorem is_ones (hW : 0 < W) : Is W l (pk W (fun _ => 1) l) (fun _ => 1) := Is.of _ fun _ _ => Nat.one_lt_two_pow (by omega)
theorem land_lt {a b n : Nat} (h : b < 2^n) : a &&& b < 2^n := Nat.lt_of_le_of_lt Nat.and_le_right h
theorem lt_top {a h : Nat} (b : a < 2^h) : a < 2^(h+1) := Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))
theorem full_lt (n : Nat) : 2^n - 1 < 2^n := Nat.sub_lt (Nat.two_pow_pos n) (by decide)

/-! De 36 tweepuntslijnen op negen punten. -/
def twos : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384]
def setOf (l : List Nat) : Nat := List.rec 0 (fun m _ r => Nat.lor (Nat.pow 2 m) r) l
theorem setOf_bit (l : List Nat) (j : Nat) : (setOf l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [show setOf [] = 0 from rfl]
  | cons m l ih =>
    change (2^m ||| setOf l).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, eq_comm]
def twoSet : Nat := 39402006196394479214415027136561854744625108683518466637604903230225646352148881110021166265424072915702733581194856
theorem twoSet_bit (j : Nat) : twoSet.testBit j = true ↔ j ∈ twos := by
  rw [show twoSet = setOf twos by decide +kernel, setOf_bit]

theorem eq_beq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
section
open List (range)
/-! ## Uitlezen van een strook -/
theorem pk_get {X : Type} {W : Nat} (f : X → Nat) : ∀ (l : List X) (k : Nat) (hk : k < l.length), (∀ x ∈ l, f x < 2^W) →
    (pk W f l >>> (W*k)) &&& (2^W-1) = f l[k]
  | x :: l, 0, _, h => by
    rw [pk_cons, Nat.mul_zero, Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (h x (by simp))]; rfl
  | x :: l, k+1, hk, h => by
    have e : pk W f (x :: l) >>> (W*(k+1)) = pk W f l >>> (W*k) := by
      rw [pk_cons, show W*(k+1) = W + W*k by ring, Nat.shiftRight_add]
      congr 1
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos W), Nat.div_eq_of_lt (h x (by simp)), Nat.add_zero]
    rw [e, pk_get f l k (by simpa using hk) (fun y hy => h y (by simp [hy]))]; rfl
theorem pk_out {X : Type} {W : Nat} (f : X → Nat) : ∀ (l : List X) (k : Nat), l.length ≤ k → (∀ x ∈ l, f x < 2^W) →
    (pk W f l >>> (W*k)) &&& (2^W-1) = 0
  | [], k, _, _ => by simp [pk_nil]
  | x :: l, 0, h, _ => by simp at h
  | x :: l, k+1, hk, h => by
    have e : pk W f (x :: l) >>> (W*(k+1)) = pk W f l >>> (W*k) := by
      rw [pk_cons, show W*(k+1) = W + W*k by ring, Nat.shiftRight_add]
      congr 1
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos W), Nat.div_eq_of_lt (h x (by simp)), Nat.add_zero]
    rw [e, pk_out f l k (by simpa using hk) (fun y hy => h y (by simp [hy]))]

def lane (W T k : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul W k)) (Nat.sub (Nat.pow 2 W) 1)
def cut (W x : Nat) : Nat := Nat.land x (Nat.sub (Nat.pow 2 W) 1)
theorem cut_lt (W x : Nat) : cut W x < 2^W := land_lt (full_lt W)
theorem pk_testBit {X : Type} {W : Nat} (f : X → Nat) (l : List X) (h : ∀ x ∈ l, f x < 2^W) (a : Nat) {b : Nat} (hb : b < W) :
    (pk W f l).testBit (W*a+b) = ((l[a]?.map f).getD 0).testBit b := by
  have e : (pk W f l).testBit (W*a+b) = ((pk W f l >>> (W*a)) &&& (2^W-1)).testBit b := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.and_true]
  rw [e]
  by_cases ha : a < l.length
  · rw [pk_get f l a ha h, List.getElem?_eq_getElem ha]; rfl
  · rw [pk_out f l a (by omega) h, List.getElem?_eq_none (by omega)]; rfl

/-- zet bit `j` van `d` op plaats `(nc+1)*j`: kopieën op afstand `nc`, dan de diagonaal -/
def diag (M O d : Nat) : Nat := Nat.land (Nat.mul M d) O
theorem diag_is {nc nd d : Nat} (le : nd ≤ nc) (hd : d < 2^nd) :
    Is (nc+1) (List.range nd) (diag (pk nc (fun _ => 1) (List.range nd)) (pk (nc+1) (fun _ => 1) (List.range nd)) d)
      (fun j => if d.testBit j then 1 else 0) := by
  rcases Nat.eq_zero_or_pos nc with z | pos
  · have : nd = 0 := by omega
    subst this
    refine ⟨?_, by simp⟩
    rw [List.range_zero, pk_nil, pk_nil, pk_nil]
    change (0 * d) &&& 0 = 0
    simp
  have lt1 : ∀ j ∈ List.range nd, (if d.testBit j then 1 else 0) < 2^(nc+1) := fun j _ => by
    split
    · exact Nat.one_lt_two_pow (by omega)
    · exact Nat.two_pow_pos _
  refine ⟨?_, lt1⟩
  have dn : d < 2^nc := Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) le)
  have mul : Nat.mul (pk nc (fun _ => 1) (List.range nd)) d = pk nc (fun _ => d) (List.range nd) :=
    (pk_mul _ _ _).trans (pk_congr fun _ _ => Nat.one_mul _)
  change (Nat.mul (pk nc (fun _ => 1) (List.range nd)) d) &&& (pk (nc+1) (fun _ => 1) (List.range nd)) = _
  rw [mul]
  apply Nat.eq_of_testBit_eq; intro p
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < nc+1 ∧ p = (nc+1)*a+b :=
    ⟨p / (nc+1), p % (nc+1), Nat.mod_lt _ (by omega), (Nat.div_add_mod ..).symm⟩
  rw [Nat.testBit_and, pk_testBit _ _ (fun _ _ => Nat.one_lt_two_pow (by omega)) a hb, pk_testBit _ _ lt1 a hb]
  by_cases ha : a < nd
  · rw [List.getElem?_range ha]
    simp only [Option.map_some, Option.getD_some]
    rcases Nat.eq_zero_or_pos b with z | bp
    · subst z
      rw [show (nc+1)*a+0 = nc*a+a by ring, pk_testBit _ _ (fun _ _ => dn) a (by omega : a < nc), List.getElem?_range ha]
      simp only [Option.map_some, Option.getD_some]
      cases d.testBit a <;> simp
    · obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
      cases d.testBit a <;> simp [Nat.testBit_succ]
  · rw [List.getElem?_eq_none (by simpa using ha)]; simp

end
end EFLQuick
