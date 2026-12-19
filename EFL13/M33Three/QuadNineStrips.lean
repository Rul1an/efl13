module
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNinePack4
public import Mathlib.Tactic.Ring
/-!
# Viertallen in stroken controleren

`chunk` en `part8` lopen alle viertallen onderling losse kaarten langs. Hier staat een hele stapel
kaarten als één getal: per kaart een strook met onderin de kleuren en daarboven de lijnen. Voor
een tweetal `x, y` en een vierde kaart `u` controleert één optelling alle derde kaarten tegelijk.
`part8_strips` en `chunk_strips` bewijzen dat de oude controle volgt.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Strips
open Finset LL Route8
section Pack
variable {X : Type} (W : ℕ)

noncomputable def pk (f : X → ℕ) (l : List X) : ℕ :=
  List.rec 0 (fun x _ r => Nat.add (f x) (Nat.shiftLeft r W)) l

variable {W}
theorem pk_cons (f : X → ℕ) (x : X) (l : List X) : pk W f (x :: l) = 2^W * pk W f l + f x := by
  change f x + (pk W f l <<< W) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem pk_inj {f g : X → ℕ} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W)
    (h : pk W f l = pk W g l) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [pk_cons, pk_cons] at h
    have a := hf x (by simp)
    have b := hg x (by simp)
    have e : f x = g x := by
      have t : (2^W * pk W f l + f x) % 2^W = (2^W * pk W g l + g x) % 2^W := by rw [h]
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at t
    have t : pk W f l = pk W g l := by
      rw [e] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos W) (Nat.add_right_cancel h)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact e
    · exact ih (fun z hz => hf z (by simp [hz])) (fun z hz => hg z (by simp [hz])) t y hy

theorem pk_add (f g : X → ℕ) (l : List X) : pk W f l + pk W g l = pk W (fun x => f x + g x) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [pk_cons, pk_cons, pk_cons, ← ih]; ring

theorem pk_mul (f : X → ℕ) (c : ℕ) (l : List X) : pk W f l * c = pk W (fun x => f x * c) l := by
  induction l with
  | nil => exact Nat.zero_mul c
  | cons x l ih => rw [pk_cons, pk_cons, ← ih]; ring

theorem pk_bit (op : ℕ → ℕ → ℕ) (b : Bool → Bool → Bool)
    (hop : ∀ x y j, (op x y).testBit j = b (x.testBit j) (y.testBit j)) (h0 : op 0 0 = 0)
    (hlt : ∀ x y, x < 2^W → y < 2^W → op x y < 2^W)
    {f g : X → ℕ} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W) :
    op (pk W f l) (pk W g l) = pk W (fun x => op (f x) (g x)) l := by
  induction l with
  | nil => exact h0
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy]))]
    apply Nat.eq_of_testBit_eq
    intro j
    have a := hf x (by simp)
    have c := hg x (by simp)
    rw [hop, Nat.testBit_two_pow_mul_add _ a, Nat.testBit_two_pow_mul_add _ c,
      Nat.testBit_two_pow_mul_add _ (hlt _ _ a c)]
    split <;> rw [hop]

variable (W) in
/-- `v` stelt `f` voor op de lijst `l`. -/
def Is (l : List X) (v : ℕ) (f : X → ℕ) : Prop := v = pk W f l ∧ ∀ x ∈ l, f x < 2^W

variable {l : List X} {v w o : ℕ} {f g : X → ℕ}
theorem Is.eq (a : Is W l v f) (b : Is W l w g) (h : v = w) : ∀ x ∈ l, f x = g x := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact pk_inj hf hg h
theorem Is.land (a : Is W l v f) (b : Is W l w g) : Is W l (Nat.land v w) (fun x => f x &&& g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_bit (fun x y => x &&& y) (· && ·) (fun _ _ _ => Nat.testBit_and ..) rfl
    (fun _ _ a _ => Nat.lt_of_le_of_lt Nat.and_le_left a) hf hg,
    fun x hx => Nat.lt_of_le_of_lt Nat.and_le_left (hf x hx)⟩
theorem Is.lor (a : Is W l v f) (b : Is W l w g) : Is W l (Nat.lor v w) (fun x => f x ||| g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_bit (fun x y => x ||| y) (· || ·) (fun _ _ _ => Nat.testBit_or ..) rfl
    (fun _ _ a b => Nat.or_lt_two_pow a b) hf hg, fun x hx => Nat.or_lt_two_pow (hf x hx) (hg x hx)⟩
theorem Is.add (a : Is W l v f) (b : Is W l w g) (h : ∀ x ∈ l, f x + g x < 2^W) :
    Is W l (Nat.add v w) (fun x => f x + g x) := by
  obtain ⟨rfl, _⟩ := a
  obtain ⟨rfl, _⟩ := b
  exact ⟨pk_add .., h⟩
theorem Is.const (ho : Is W l o (fun _ => 1)) (c : ℕ) (hc : c < 2^W) :
    Is W l (Nat.mul o c) (fun _ => c) := by
  obtain ⟨rfl, _⟩ := ho
  refine ⟨?_, fun _ _ => hc⟩
  change pk W (fun _ => 1) l * c = _
  rw [pk_mul]; simp only [Nat.one_mul]
/-- Het topveld van elke strook een plaats omlaag halen. -/
theorem Is.down {p : ℕ} (hp : p + 1 < W) (a : Is W l v f) (b : Is W l w (fun _ => 2^p)) :
    Is W l (Nat.land (Nat.shiftRight v 1) w) (fun x => (f x >>> 1) &&& 2^p) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, _⟩ := b
  have c : 2^p < 2^W := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨?_, fun x _ => Nat.lt_of_le_of_lt Nat.and_le_right c⟩
  change (pk W f l >>> 1) &&& _ = _
  induction l with
  | nil => change (0 >>> 1) &&& 0 = 0; simp
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih (fun y hy => hf y (by simp [hy])) (fun _ _ => c)]
    apply Nat.eq_of_testBit_eq
    intro j
    have a := hf x (by simp)
    have r : (f x >>> 1) &&& 2^p < 2^W := Nat.lt_of_le_of_lt Nat.and_le_right c
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ a,
      Nat.testBit_two_pow_mul_add _ c, Nat.testBit_two_pow_mul_add _ r]
    by_cases h : j < W
    · simp only [h, ite_true, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases h2 : 1 + j < W
      · simp [h2]
      · have : (2^p).testBit j = false := by
          rw [Nat.testBit_two_pow]; simp; omega
        simp [this]
    · simp only [h, ite_false, show ¬ 1 + j < W by omega, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [show 1 + j - W = 1 + (j - W) by omega]
end Pack

/-- lijnen boven, kleuren onder; alles buiten het veld valt weg -/
noncomputable def word (n s a b : ℕ) : ℕ :=
  Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.pow 2 s) 1)) n) (Nat.land b (Nat.sub (Nat.pow 2 n) 1))

theorem word_bit (n s a b j : ℕ) : (word n s a b).testBit j =
    ((decide (n ≤ j) && a.testBit (j-n) && decide (j-n < s)) || (b.testBit j && decide (j < n))) := by
  change (((a &&& (2^s-1)) <<< n) ||| (b &&& (2^n-1))).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Bool.and_assoc]
theorem word_lt (n s a b : ℕ) : word n s a b < 2^(n+s) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [word_bit]
  have : ¬ j - n < s := by omega
  have : ¬ j < n := by omega
  simp [*]

/-- Een stapel: enen, opvulling, topbits, en per vierde kaart de bijbehorende stroken. -/
structure Deck where
  o : ℕ
  m : ℕ
  h : ℕ
  z : List (ℕ × ℕ × ℕ)

/-- de derde kaarten `T`, gecombineerd met de vierde kaart `(a,b)` -/
noncomputable def join (n s o m T a b : ℕ) : ℕ :=
  Nat.lor (Nat.land T (Nat.mul o (word n s (Nat.sub (Nat.pow 2 s) 1) b)))
    (Nat.land (Nat.shiftRight (Nat.add (Nat.land T (Nat.mul o (word n s a 0))) m) 1) (Nat.mul o (Nat.pow 2 (Nat.add n s))))

/-- per vierde kaart: lijnen, stroken, kleuren -/
noncomputable def entries (n s o m T : ℕ) (C : List Ticket) : List (ℕ × ℕ × ℕ) :=
  List.rec [] (fun u _ r => (u.1, join n s o m T u.1 u.2.2, u.2.2) :: r) C

noncomputable def deck (n s : ℕ) (A C : List Ticket) : Deck :=
  let W := Nat.add (Nat.add n s) 2
  let o := pk W (fun _ => 1) A
  let m := Nat.mul o (Nat.sub (Nat.pow 2 (Nat.succ (Nat.add n s))) 1)
  let T := pk W (fun t : Ticket => word n s t.1 t.2.2) A
  ⟨o, m, Nat.mul o (Nat.pow 2 (Nat.succ (Nat.add n s))),
    entries n s o m T C⟩

/-- de stapel zonder de kaarten die `a` raken -/
noncomputable def trim (a : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec [] (fun u _ r => Bool.rec r (u :: r) (Nat.beq (Nat.land a u.1) 0)) l
noncomputable def sift (a : ℕ) (d : Deck) : Deck := ⟨d.o, d.m, d.h, trim a d.z⟩

noncomputable def walk (c q m h : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec true (fun u _ r => Bool.rec r
    (Bool.rec false r (Nat.beq (Nat.land (Nat.add (Nat.land u.2.1 q) m) h) h)) (Nat.beq (Nat.land c u.1) 0)) l
noncomputable def ask (n s c v o : ℕ) : ℕ := Nat.mul o (Nat.lor (word n s c v) (Nat.pow 2 (Nat.add n s)))
noncomputable def scan (n s c v : ℕ) (d : Deck) : Bool := walk c (ask n s c v d.o) d.m d.h d.z

theorem trim_mem {a : ℕ} {u : ℕ × ℕ × ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, u ∈ l → a &&& u.1 = 0 → u ∈ trim a l
  | [], h, _ => by simp at h
  | x :: l, h, e => by
    change u ∈ (Bool.rec (trim a l) (x :: trim a l) _ : List _)
    rcases List.mem_cons.mp h with rfl | h
    · rw [show Nat.land a u.1 = 0 from e]; exact List.mem_cons_self
    · have := trim_mem h e
      cases Nat.beq (Nat.land a x.1) 0
      · exact this
      · exact List.mem_cons_of_mem _ this

/-- wat een geslaagde stapel betekent -/
def Good (A C : List Ticket) (c v : ℕ) : Prop :=
  ∀ t ∈ A, ∀ u ∈ C, c &&& t.1 = 0 → c &&& u.1 = 0 → t.1 &&& u.1 = 0 → v &&& t.2.2 &&& u.2.2 ≠ 0

theorem walk_mem {c q m h : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, walk c q m h l = true →
    ∀ u ∈ l, c &&& u.1 = 0 → Nat.land (Nat.add (Nat.land u.2.1 q) m) h = h
  | [], _, u, hu, _ => by simp at hu
  | x :: l, ok, u, hu, e => by
    change (Bool.rec (walk c q m h l) (Bool.rec false (walk c q m h l) _) _ : Bool) = true at ok
    have tail : walk c q m h l = true := by
      revert ok
      cases Nat.beq (Nat.land c x.1) 0 <;> cases Nat.beq (Nat.land (Nat.add (Nat.land x.2.1 q) m) h) h <;> simp
    rcases List.mem_cons.mp hu with rfl | hu
    · have z : Nat.beq (Nat.land c u.1) 0 = true := by
        rw [show Nat.land c u.1 = 0 from e]; rfl
      rw [z] at ok
      cases k : Nat.beq (Nat.land (Nat.add (Nat.land u.2.1 q) m) h) h
      · rw [k] at ok; cases ok
      · exact Nat.eq_of_beq_eq_true k
    · exact walk_mem tail u hu e

theorem entries_mem {n s o m T : ℕ} {u : Ticket} : ∀ {C : List Ticket}, u ∈ C →
    (u.1, join n s o m T u.1 u.2.2, u.2.2) ∈ entries n s o m T C
  | [], h => by simp at h
  | y :: C, h => by
    change _ ∈ _ :: entries n s o m T C
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (entries_mem h)

theorem nonzero_of_top {H x : ℕ} (h : (x + (2^H-1)) &&& 2^H = 2^H) : x ≠ 0 := by
  rintro rfl
  have b := congrArg (Nat.testBit · H) h
  simp only [Nat.zero_add, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_two_pow_sub_one] at b
  simp at b

theorem nonzero_of_down {p x : ℕ} (h : ((x + (2^(p+1)-1)) >>> 1) &&& 2^p ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply h
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.zero_add, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.zero_testBit]
  simp; omega

theorem exists_bit {x : ℕ} (h : x ≠ 0) : ∃ j, x.testBit j = true := by
  by_contra! e
  exact h (Nat.eq_of_testBit_eq (fun k => by simp [e k]))

theorem core {n s c v : ℕ} {A : List Ticket} {u : Ticket}
    (e : Nat.land (Nat.add (Nat.land (join n s (deck n s A []).o (deck n s A []).m
      (pk (n+s+2) (fun t : Ticket => word n s t.1 t.2.2) A) u.1 u.2.2) (ask n s c v (deck n s A []).o))
      (deck n s A []).m) (deck n s A []).h = (deck n s A []).h) :
    ∀ t ∈ A, c &&& t.1 = 0 → t.1 &&& u.1 = 0 → v &&& t.2.2 &&& u.2.2 ≠ 0 := by
  intro t ht ct tu
  let W := n+s+2
  let o := pk W (fun _ : Ticket => 1) A
  let m := Nat.mul o (2^(n+s+1)-1)
  let T := pk W (fun t : Ticket => word n s t.1 t.2.2) A
  have le {a b : ℕ} (h : a < 2^b) (g : b ≤ W) : a < 2^W := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) g)
  have ho : Is W A o (fun _ => 1) := ⟨rfl, fun _ _ => Nat.one_lt_two_pow (by omega)⟩
  have ps : 2^(n+s+1) + 2^(n+s+1) = 2^W := by rw [show W = n+s+1+1 from rfl, Nat.pow_succ 2 (n+s+1)]; omega
  have ph : 2^(n+s) + 2^(n+s) = 2^(n+s+1) := by rw [Nat.pow_succ]; omega
  have hm : Is W A m (fun _ => 2^(n+s+1)-1) := ho.const _ (by have := Nat.two_pow_pos (n+s+1); omega)
  have hT : Is W A T (fun t => word n s t.1 t.2.2) := ⟨rfl, fun _ _ => le (word_lt ..) (by omega)⟩
  have hc := (hT.land (ho.const (word n s u.1 0) (le (word_lt ..) (by omega)))).add hm (by
    intro x _
    have : word n s x.1 x.2.2 &&& word n s u.1 0 < 2^(n+s) := Nat.lt_of_le_of_lt Nat.and_le_left (word_lt ..)
    omega)
  have hj := (hT.land (ho.const (word n s (2^s-1) u.2.2) (le (word_lt ..) (by omega)))).lor
    (hc.down (p := n+s) (by omega) (ho.const _ (le (Nat.pow_lt_pow_right (by decide) (by omega : n+s < n+s+1)) (by omega))))
  have small (x : Ticket) : ((word n s x.1 x.2.2 &&& word n s (2^s-1) u.2.2) |||
      ((((word n s x.1 x.2.2 &&& word n s u.1 0) + (2^(n+s+1)-1)) >>> 1) &&& 2^(n+s))) < 2^(n+s+1) :=
    Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_trans (word_lt ..) (Nat.pow_lt_pow_right (by decide) (by omega))))
      (Nat.lt_of_le_of_lt Nat.and_le_right (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hq := ho.const (word n s c v ||| 2^(n+s)) (le (Nat.or_lt_two_pow (n := n+s+1)
    (Nat.lt_trans (word_lt ..) (Nat.pow_lt_pow_right (by decide) (by omega))) (Nat.pow_lt_pow_right (by decide) (by omega))) (by omega))
  have hh := ho.const (2^(n+s+1)) (Nat.pow_lt_pow_right (by decide) (by omega))
  have fin := (((hj.land hq).add hm (by
    intro x _
    have := Nat.lt_of_le_of_lt (Nat.and_le_left (m := word n s c v ||| 2^(n+s))) (small x)
    omega)).land hh).eq hh e t ht
  obtain ⟨j, hj⟩ := exists_bit (nonzero_of_top fin)
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    word_bit, word_bit] at hj
  have qbit := hj.2
  rw [Nat.testBit_or, word_bit, Nat.testBit_two_pow] at qbit
  rcases hj.1 with ⟨a, b⟩ | a
  · by_cases k : j < n
    · have k' : ¬ n ≤ j := by omega
      have k2 : ¬ n + s = j := by omega
      simp [k, k', k2] at a b qbit
      intro z
      have := congrArg (Nat.testBit · j) z
      simp [Nat.testBit_and, a, b, qbit] at this
    · have k' : n ≤ j := by omega
      simp [k, k'] at a b qbit
      have k2 : ¬ n + s = j := by omega
      simp [k2] at qbit
      have := congrArg (Nat.testBit · (j-n)) ct
      simp [Nat.testBit_and, a.1, qbit.1] at this
  · have nz : ((((word n s t.1 t.2.2 &&& word n s u.1 0) + (2^(n+s+1)-1)) >>> 1) &&& 2^(n+s)) ≠ 0 := by
      intro z; rw [z] at a; simp at a
    obtain ⟨i, hi⟩ := exists_bit (nonzero_of_down nz)
    rw [Nat.testBit_and, word_bit, word_bit] at hi
    by_cases k : i < n
    · have k' : ¬ n ≤ i := by omega
      simp [k, k'] at hi
    · simp [k] at hi
      have := congrArg (Nat.testBit · (i-n)) tu
      simp [Nat.testBit_and, hi.1.1, hi.2.1] at this

theorem scan_good {n s a c v : ℕ} {A C : List Ticket} (sub : ∀ x, c &&& x = 0 → a &&& x = 0)
    (ok : scan n s c v (sift a (deck n s A C)) = true) : Good A C c v := by
  intro t ht u hu ct cu tu
  exact core (walk_mem ok _ (trim_mem (entries_mem hu) (sub _ cu)) cu) t ht ct tu

/-! ## Van stapels naar `chunk` en `part8` -/
noncomputable def allR {X : Type} (p : X → Bool) (l : List X) : Bool :=
  List.rec true (fun x _ r => Bool.rec false r (p x)) l
theorem allR_iff {X : Type} (p : X → Bool) (l : List X) : allR p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [show allR p [] = true from rfl]
  | cons a l ih =>
    change (Bool.rec false (allR p l) (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

/-- alle tweede kaarten `y` die los van `x` zijn, elk tegen alle stapels -/
noncomputable def rows (n s a v : ℕ) (ds : List Deck) (ys : List Ticket) : Bool :=
  allR (fun y => Bool.rec true (allR (scan n s (Nat.lor a y.1) (Nat.land v y.2.2)) ds) (Nat.beq (Nat.land a y.1) 0)) ys

theorem rows_good {n s a v : ℕ} {ds : List Deck} {ys : List Ticket} (ok : rows n s a v ds ys = true)
    {y : Ticket} (hy : y ∈ ys) (ay : a &&& y.1 = 0) {d : Deck} (hd : d ∈ ds) :
    scan n s (a ||| y.1) (v &&& y.2.2) d = true := by
  have h := (allR_iff _ _).mp ok y hy
  rw [show Nat.land a y.1 = 0 from ay] at h
  exact (allR_iff _ _).mp h d hd

theorem first {a b c : ℕ} (h : (a ||| b) &&& c = 0) : a &&& c = 0 := by
  rw [Nat.and_or_distrib_right] at h
  exact (Nat.or_eq_zero_iff.mp h).1
theorem loose {a b c : ℕ} (h : a &&& c = 0) (g : b &&& c = 0) : (a ||| b) &&& c = 0 := by
  rw [Nat.and_or_distrib_right, h, g]; rfl

/-- nieuwe controle van `chunk` -/
noncomputable def chunkS (B : Piles) (z start k : ℕ) : Bool :=
  let n := Nat.succ (Nat.log2 z)
  let ds := [deck n 449 (B 3) (B 2)]
  part (fun x tail => rows n 449 x.1 (Nat.land z x.2.2) (ds.map (sift x.1)) tail) k ((B 4).drop start)

theorem part_mono {f g : Ticket → List Ticket → Bool} (h : ∀ x t, f x t = true → g x t = true) :
    ∀ n xs, part f n xs = true → part g n xs = true
  | 0, _, _ => rfl
  | _+1, [], _ => rfl
  | n+1, x::xs, ok => by
    rw [part, Bool.and_eq_true] at ok ⊢
    exact ⟨h _ _ ok.1, part_mono h n xs ok.2⟩

theorem near_iff {x v : Ticket} {xs : List Ticket} : v ∈ neighbors x xs ↔ v ∈ xs ∧ x.1 &&& v.1 = 0 := by
  unfold neighbors; rw [List.mem_filter]; simp

theorem chunk_strips {B : Piles} {z start k : ℕ} (ok : chunkS B z start k = true) :
    FourPair.chunk B z start k = true := by
  refine part_mono (fun x tail h => ?_) k _ ok
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨my, xy⟩ := near_iff.mp hy
  have g := scan_good (fun _ => first) (rows_good h my xy List.mem_cons_self)
  apply List.all_eq_true.mpr
  intro t ht
  apply List.all_eq_true.mpr
  intro u hu
  obtain ⟨ht, yt⟩ := near_iff.mp ht
  obtain ⟨ht, xt⟩ := near_iff.mp ht
  obtain ⟨hu, tu⟩ := near_iff.mp hu
  obtain ⟨hu, yu⟩ := near_iff.mp hu
  obtain ⟨hu, xu⟩ := near_iff.mp hu
  exact bne_iff_ne.mpr (g t ht u hu (loose xt yt) (loose xu yu) tu)

theorem visit_of {f : Ticket → List Ticket → Bool} : ∀ {xs : List Ticket},
    (∀ x ∈ xs, ∀ tail, (∀ v ∈ tail, v ∈ xs) → f x tail = true) → visit f xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [visit, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self xs fun _ => List.mem_cons_of_mem _,
      visit_of fun y hy t ht => h y (List.mem_cons_of_mem _ hy) t fun v hv => List.mem_cons_of_mem _ (ht v hv)⟩

/-- `P` is een deel van `B`, en alles erin is los van `c`. -/
def Within (P B : Piles) (c : ℕ) := ∀ i, ∀ v ∈ P i, v ∈ B i ∧ c &&& v.1 = 0

theorem slide_mem {P : Piles} {j : ℕ} {x : Ticket} {tail : List Ticket} (sub : ∀ v ∈ tail, v ∈ P j)
    {i : ℕ} {v : Ticket} (h : v ∈ slide P j x tail i) : v ∈ P i ∧ x.1 &&& v.1 = 0 := by
  unfold slide at h
  obtain ⟨h, e⟩ := near_iff.mp h
  refine ⟨?_, e⟩
  by_cases q : i = j
  · rw [ite_eq_left q] at h; rw [q]; exact sub v h
  · rw [ite_eq_right q] at h; exact h

theorem flow_two {P B : Piles} {c v cap m : ℕ} (w : Within P B c)
    (g : ∀ j ∈ maxima 2 cap m, Good (B j) (B (m-j)) c v) : flow 2 cap m P v = true := by
  rw [flow]
  apply List.all_eq_true.mpr
  intro j hj
  apply visit_of
  intro t ht tail sub
  rw [flow]
  apply List.all_eq_true.mpr
  intro u hu
  obtain ⟨hu, tu⟩ := slide_mem sub hu
  exact bne_iff_ne.mpr (g j hj t (w j t ht).1 u (w _ u hu).1 (w j t ht).2 (w _ u hu).2 tu)

/-- de stapels die bij grootste maat `j` en totaal `m` horen -/
noncomputable def plan (n s : ℕ) (B : Piles) (j m : ℕ) : List (ℕ × List Deck) :=
  (maxima 3 j m).map fun i => (i, (maxima 2 i (m-i)).map fun k => deck n s (B k) (B (m-i-k)))

noncomputable def pickS (n s : ℕ) (B : Piles) (z j : ℕ) (pl : List (ℕ × List Deck)) (x : Ticket) (tail : List Ticket) : Bool :=
  allR (fun q => rows n s x.1 (Nat.land z x.2.2) (q.2.map (sift x.1)) (Bool.rec (B q.1) tail (Nat.beq q.1 j))) pl

/-- nieuwe controle van `part8` -/
noncomputable def part8S (B : Piles) (m z j start k : ℕ) : Bool :=
  let n := Nat.succ (Nat.log2 z)
  let pl := plan n 449 B j (m-j)
  part (pickS n 449 B z j pl) k ((B j).drop start)

theorem pick_strips {n s : ℕ} {B : Piles} {m z j : ℕ} {x : Ticket} {tail : List Ticket} (sub : ∀ v ∈ tail, v ∈ B j)
    (ok : pickS n s B z j (plan n s B j (m-j)) x tail = true) : Route8.pick B m z j x tail = true := by
  have ok := (allR_iff _ _).mp ok
  unfold Route8.pick
  rw [flow]
  apply List.all_eq_true.mpr
  intro i hi
  have g := ok _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  apply visit_of
  intro y hy t2 sub2
  have y2 := slide_mem sub hy
  have my : y ∈ (Bool.rec (B i) tail (Nat.beq i j) : List Ticket) := by
    unfold slide at hy
    have h := (near_iff.mp hy).1
    cases e : Nat.beq i j
    · exact y2.1
    · rw [ite_eq_left (Nat.eq_of_beq_eq_true e)] at h; exact h
  refine flow_two (B := B) (c := x.1 ||| y.1) ?_ ?_
  · intro a b hb
    obtain ⟨hb, yb⟩ := slide_mem sub2 hb
    obtain ⟨hb, xb⟩ := slide_mem sub hb
    exact ⟨hb, loose xb yb⟩
  · intro k hk
    exact scan_good (fun _ => first) (rows_good g my y2.2 (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩))

theorem part_drop {f g : Ticket → List Ticket → Bool} {all : List Ticket}
    (h : ∀ x t, (∀ v ∈ t, v ∈ all) → f x t = true → g x t = true) :
    ∀ n xs, (∀ v ∈ xs, v ∈ all) → part f n xs = true → part g n xs = true
  | 0, _, _, _ => rfl
  | _+1, [], _, _ => rfl
  | n+1, x::xs, sub, ok => by
    rw [part, Bool.and_eq_true] at ok ⊢
    have sub' : ∀ v ∈ xs, v ∈ all := fun v hv => sub v (List.mem_cons_of_mem _ hv)
    exact ⟨h _ _ sub' ok.1, part_drop h n xs sub' ok.2⟩

theorem part8_strips {B : Piles} {m z j start k : ℕ} (ok : part8S B m z j start k = true) :
    part8 B m z j start k = true :=
  part_drop (fun _ _ sub h => pick_strips sub h) k _ (fun _ hv => List.mem_of_mem_drop hv) ok

/-! ## Vier kaarten van dezelfde grootte: alleen `u` na `y` nalopen -/
noncomputable def later2 (n s a v o m h : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec true (fun y t r => Bool.rec false r
    (walk (Nat.lor a y.1) (ask n s (Nat.lor a y.1) (Nat.land v y.2.2) o) m h t)) l
noncomputable def partE (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Bool) (k : ℕ) : List (ℕ × ℕ × ℕ) → Bool :=
  Nat.rec (fun _ => true) (fun _ r l => List.rec true (fun x t _ => Bool.rec false (r t) (f x t)) l) k
/-- nieuwe controle van `part8` als `m = 4*j` -/
noncomputable def evenS (n s : ℕ) (B : Piles) (z j start k : ℕ) : Bool :=
  let d := deck n s (B j) (B j)
  partE (fun x t => later2 n s x.1 (Nat.land z x.2.2) d.o d.m d.h (trim x.1 t)) k (d.z.drop start)

theorem entries_drop {n s o m T : ℕ} : ∀ (k : ℕ) (C : List Ticket), entries n s o m T (C.drop k) = (entries n s o m T C).drop k
  | 0, _ => rfl
  | k+1, [] => rfl
  | k+1, _ :: C => entries_drop k C
theorem entries_trim {n s o m T : ℕ} {x : Ticket} : ∀ C : List Ticket,
    trim x.1 (entries n s o m T C) = entries n s o m T (neighbors x C)
  | [] => rfl
  | y :: C => by
    change (Bool.rec (trim x.1 (entries n s o m T C)) (_ :: trim x.1 (entries n s o m T C)) (Nat.beq (Nat.land x.1 y.1) 0) : List _) = _
    rw [entries_trim C]
    unfold neighbors
    cases e : Nat.beq (Nat.land x.1 y.1) 0
    · have : (x.1 &&& y.1 == 0) = false := e
      rw [List.filter_cons, this]; rfl
    · have : (x.1 &&& y.1 == 0) = true := e
      rw [List.filter_cons, this]; rfl
theorem and_rec {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by
  cases b <;> simp_all

theorem maxima_top {n j i : ℕ} (pos : 0 < n) (h : i ∈ maxima n j (n*j)) : i = j := by
  obtain ⟨a, b⟩ := List.mem_filter.mp h
  have a := List.mem_range.mp a
  have b := (of_decide_eq_true b).2
  have := Nat.le_of_mul_le_mul_left b pos
  omega

theorem later2_visit {n s a v j : ℕ} {B P : Piles} (w : Within P B a) : ∀ ys : List Ticket, (∀ y ∈ ys, y ∈ P j) →
    later2 n s a v (deck n s (B j) []).o (deck n s (B j) []).m (deck n s (B j) []).h
      (entries n s (deck n s (B j) []).o (deck n s (B j) []).m (pk (n+s+2) (fun t : Ticket => word n s t.1 t.2.2) (B j)) ys) = true →
    visit (fun y tail => flow 2 j (2*j) (slide P j y tail) (v &&& y.2.2)) ys = true
  | [], _, _ => rfl
  | y :: ys, sub, ok => by
    obtain ⟨now, rest⟩ := and_rec ok
    have sub' : ∀ v ∈ ys, v ∈ P j := fun v hv => sub v (List.mem_cons_of_mem _ hv)
    rw [visit, Bool.and_eq_true]
    refine ⟨?_, later2_visit w ys sub' rest⟩
    rw [flow]
    apply List.all_eq_true.mpr
    intro i hi
    obtain rfl := maxima_top (by decide) hi
    apply visit_of
    intro t ht tail sub2
    rw [flow]
    apply List.all_eq_true.mpr
    intro u hu
    rw [show 2*i-i = i by omega] at hu
    obtain ⟨hu, tu⟩ := slide_mem sub2 hu
    obtain ⟨ht, yt⟩ := slide_mem sub' ht
    have hu' : u ∈ ys ∧ y.1 &&& u.1 = 0 := by
      unfold slide at hu
      rw [ite_eq_left rfl] at hu
      exact near_iff.mp hu
    have au := (w i u (sub' u hu'.1)).2
    exact bne_iff_ne.mpr (core (walk_mem now _ (entries_mem hu'.1) (loose au hu'.2)) t (w i t ht).1
      (loose (w i t ht).2 yt) tu)

theorem even_any {n s : ℕ} {B : Piles} {m z j start k : ℕ} (hm : m = 4*j) (ok : evenS n s B z j start k = true) :
    part8 B m z j start k = true := by
  subst hm
  unfold part8
  replace ok : partE (fun x t => later2 n s x.1 (Nat.land z x.2.2)
      (deck n s (B j) []).o (deck n s (B j) []).m
      (deck n s (B j) []).h (trim x.1 t)) k
      ((entries n s (deck n s (B j) []).o (deck n s (B j) []).m
        (pk (n+s+2) (fun t : Ticket => word n s t.1 t.2.2) (B j)) (B j)).drop start) = true := ok
  rw [← entries_drop] at ok
  generalize hx : (B j).drop start = xs at ok ⊢
  have sub : ∀ v ∈ xs, v ∈ B j := fun v hv => List.mem_of_mem_drop (hx ▸ hv)
  clear hx
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨now, rest⟩ := and_rec ok
      have sub' : ∀ v ∈ xs, v ∈ B j := fun v hv => sub v (List.mem_cons_of_mem _ hv)
      rw [part, Bool.and_eq_true]
      refine ⟨?_, ih xs rest sub'⟩
      change later2 _ _ _ _ _ _ _ (trim x.1 (entries _ _ _ _ _ xs)) = true at now
      rw [entries_trim] at now
      unfold Route8.pick
      rw [show 4*j-j = 3*j by omega, flow]
      apply List.all_eq_true.mpr
      intro i hi
      obtain rfl := maxima_top (by decide) hi
      rw [show 3*i-i = 2*i by omega]
      have e : slide B i x xs i = neighbors x xs := by unfold slide; rw [ite_eq_left rfl]
      rw [e]
      exact later2_visit (P := slide B i x xs) (B := B) (fun a b hb => slide_mem sub' hb) _ (by rw [e]; exact fun _ h => h) now
theorem even_strips {B : Piles} {m z j start k : ℕ} (hm : m = 4*j)
    (ok : evenS (Nat.succ (Nat.log2 z)) 449 B z j start k = true) : part8 B m z j start k = true := even_any hm ok

/-! ## `slab`: drie rijen naast een kleine rij, de laatste rij in stroken -/
structure Edge where
  o : ℕ
  m : ℕ
  h : ℕ
  t : ℕ
noncomputable def edge (n s : ℕ) (A : List Ticket) : Edge :=
  ⟨(deck n s A []).o, (deck n s A []).m, (deck n s A []).h,
    pk (Nat.add (Nat.add n s) 2) (fun t : Ticket => word n s t.1 t.2.2) A⟩
noncomputable def lane (n s : ℕ) (E : Edge) (c v : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.land E.t (Nat.mul E.o (word n s c v))) E.m) E.h) E.h

theorem lane_good {n s c v : ℕ} {A : List Ticket} (ok : lane n s (edge n s A) c v = true) :
    ∀ t ∈ A, c &&& t.1 = 0 → v &&& t.2.2 ≠ 0 := by
  intro t ht ct
  let W := n+s+2
  let o := pk W (fun _ : Ticket => 1) A
  let m := Nat.mul o (2^(n+s+1)-1)
  let T := pk W (fun t : Ticket => word n s t.1 t.2.2) A
  have le {a b : ℕ} (h : a < 2^b) (g : b ≤ W) : a < 2^W := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) g)
  have ho : Is W A o (fun _ => 1) := ⟨rfl, fun _ _ => Nat.one_lt_two_pow (by omega)⟩
  have ps : 2^(n+s+1) + 2^(n+s+1) = 2^W := by rw [show W = n+s+1+1 from rfl, Nat.pow_succ 2 (n+s+1)]; omega
  have ph : 2^(n+s) + 2^(n+s) = 2^(n+s+1) := by rw [Nat.pow_succ]; omega
  have hm : Is W A m (fun _ => 2^(n+s+1)-1) := ho.const _ (by have := Nat.two_pow_pos (n+s+1); omega)
  have hT : Is W A T (fun t => word n s t.1 t.2.2) := ⟨rfl, fun _ _ => le (word_lt ..) (by omega)⟩
  have hh := ho.const (2^(n+s+1)) (Nat.pow_lt_pow_right (by decide) (by omega))
  have fin := (((hT.land (ho.const (word n s c v) (le (word_lt ..) (by omega)))).add hm (by
    intro x _
    have : word n s x.1 x.2.2 &&& word n s c v < 2^(n+s) := Nat.lt_of_le_of_lt Nat.and_le_left (word_lt ..)
    omega)).land hh).eq hh (Nat.eq_of_beq_eq_true ok) t ht
  obtain ⟨j, hj⟩ := exists_bit (nonzero_of_top fin)
  rw [Nat.testBit_and, word_bit, word_bit] at hj
  by_cases k : j < n
  · have k' : ¬ n ≤ j := by omega
    simp [k, k'] at hj
    intro z
    have := congrArg (Nat.testBit · j) z
    simp [Nat.testBit_and, hj] at this
  · simp [k] at hj
    have := congrArg (Nat.testBit · (j-n)) ct
    simp [Nat.testBit_and, hj.1.1, hj.2.1] at this

/-- kies een voor een een losse rij en ga verder met de rest -/
noncomputable def pickR (f : List Ticket → ℕ → ℕ → Bool) (xs : List Ticket) (c v : ℕ) : Bool :=
  List.rec true (fun x t r => Bool.rec r (Bool.rec false r (f t (Nat.lor c x.1) (Nat.land v x.2.2))) (Nat.beq (Nat.land c x.1) 0)) xs
noncomputable def walkR (n s : ℕ) (E : Edge) (k : ℕ) : List Ticket → ℕ → ℕ → Bool :=
  Nat.rec (fun _ c v => lane n s E c v) (fun _ r => pickR r) k
noncomputable def frontR (n s : ℕ) (E : Edge) (hs : List Ticket) (p k : ℕ) : List Ticket → ℕ → ℕ → Bool :=
  Nat.rec (fun xs c v => walkR n s E p (xs ++ hs) c v) (fun _ r => pickR r) k
noncomputable def shortR (n s b : ℕ) (cold hot : List Ticket) (Ec Ea : Edge) (z : ℕ) (x : Ticket) : Bool :=
  Nat.rec (walkR n s Ec 2 cold x.1 (Nat.land z x.2.2))
    (fun p _ => frontR n s Ea hot p (Nat.sub 2 p) cold x.1 (Nat.land z x.2.2)) (Nat.sub b x.2.1)
/-- nieuwe controle van `slab` -/
noncomputable def slabS (b cut : ℕ) (rows small : List Ticket) (z start k : ℕ) : Bool :=
  let n := Nat.succ (Nat.log2 z)
  let cold := rows.take cut
  let hot := rows.drop cut
  let Ec := edge n 449 cold
  let Ea := edge n 449 (cold ++ hot)
  allR (shortR n 449 b cold hot Ec Ea z) ((small.drop start).take k)

/-- de rijen die los van `c` zijn -/
def free (c : ℕ) (xs : List Ticket) : List Ticket := xs.filter fun y => (c &&& y.1) == 0
theorem free_free (c : ℕ) (x : Ticket) (xs : List Ticket) : neighbors x (free c xs) = free (c ||| x.1) xs := by
  unfold neighbors free
  rw [List.filter_filter]
  congr 1; funext y
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  exact And.comm
theorem pickR_visit {f : List Ticket → ℕ → ℕ → Bool} {g : Ticket → List Ticket → Bool} {c v : ℕ} {A : List Ticket}
    (h : ∀ x t, (∀ y ∈ t, y ∈ A) → f t (c ||| x.1) (v &&& x.2.2) = true → g x (free c t) = true) :
    ∀ xs : List Ticket, (∀ y ∈ xs, y ∈ A) → pickR f xs c v = true → visit g (free c xs) = true
  | [], _, _ => rfl
  | x :: xs, sub, ok => by
    have sub' : ∀ y ∈ xs, y ∈ A := fun y hy => sub y (List.mem_cons_of_mem _ hy)
    have ok : (Bool.rec (pickR f xs c v) (Bool.rec false (pickR f xs c v) (f xs (c ||| x.1) (v &&& x.2.2)))
      (Nat.beq (Nat.land c x.1) 0) : Bool) = true := ok
    unfold free
    rw [List.filter_cons]
    cases e : Nat.beq (Nat.land c x.1) 0
    · rw [e] at ok
      rw [show ((c &&& x.1) == 0) = false from e]
      exact pickR_visit h xs sub' ok
    · rw [e] at ok
      rw [show ((c &&& x.1) == 0) = true from e, ite_eq_left rfl, visit, Bool.and_eq_true]
      obtain ⟨a, b⟩ := and_rec ok
      exact ⟨h x xs sub' a, pickR_visit h xs sub' b⟩

theorem walkR_ok {n s : ℕ} {A : List Ticket} : ∀ (k : ℕ) (xs : List Ticket) (c v : ℕ), (∀ y ∈ xs, y ∈ A) →
    walkR n s (edge n s A) k xs c v = true → Stripe3.walk (k+1) (free c xs) v = true
  | 0, xs, c, v, sub, ok => by
    rw [Stripe3.walk]
    apply visit_of
    intro x hx _ _
    obtain ⟨m, e⟩ := List.mem_filter.mp hx
    exact bne_iff_ne.mpr (lane_good ok x (sub x m) (beq_iff_eq.mp e))
  | k+1, xs, c, v, sub, ok => by
    rw [Stripe3.walk]
    refine pickR_visit (A := A) (fun x t st h => ?_) xs sub ok
    rw [free_free]
    exact walkR_ok k t _ _ st h
theorem front_zero : ∀ (k : ℕ) (xs hs : List Ticket) (v : ℕ), Stripe3.walk k xs v = true → front 0 k xs hs v = true
  | 0, _, _, _, h => h
  | k+1, xs, hs, v, h => by
    rw [front]
    rw [Stripe3.walk] at h
    revert h
    have mono : ∀ ys : List Ticket, visit (fun x tail => Stripe3.walk k (neighbors x tail) (v &&& x.2.2)) ys = true →
        visit (fun x tail => front 0 k (neighbors x tail) (neighbors x hs) (v &&& x.2.2)) ys = true := by
      intro ys
      induction ys with
      | nil => exact fun _ => rfl
      | cons y ys ih =>
        intro h
        rw [visit, Bool.and_eq_true] at h ⊢
        exact ⟨front_zero k _ _ _ h.1, ih h.2⟩
    exact mono xs
theorem frontR_ok {n s p : ℕ} {A hs : List Ticket} (sh : ∀ y ∈ hs, y ∈ A) : ∀ (k : ℕ) (xs : List Ticket) (c v : ℕ),
    (∀ y ∈ xs, y ∈ A) → frontR n s (edge n s A) hs p k xs c v = true → front (p+1) k (free c xs) (free c hs) v = true
  | 0, xs, c, v, sub, ok => by
    rw [front, show free c xs ++ free c hs = free c (xs ++ hs) from (List.filter_append ..).symm]
    exact walkR_ok p _ c v (fun y hy => (List.mem_append.mp hy).elim (sub y) (sh y)) ok
  | k+1, xs, c, v, sub, ok => by
    rw [front]
    refine pickR_visit (A := A) (fun x t st h => ?_) xs sub ok
    rw [free_free, free_free]
    exact frontR_ok sh k t _ _ st h

theorem shortR_ok {n s b cut : ℕ} {rows : List Ticket} {D : Board} {x : Ticket}
    (ok : shortR n s b (rows.take cut) (rows.drop cut) (edge n s (rows.take cut))
      (edge n s (rows.take cut ++ rows.drop cut)) (full D) x = true) : shortTest b cut rows D x = true := by
  unfold shortTest
  change front (b - x.2.1) (3 - (b - x.2.1)) (free x.1 (rows.take cut)) (free x.1 (rows.drop cut)) (full D &&& x.2.2) = true
  have ok : (Nat.rec (walkR n s (edge n s (rows.take cut)) 2 (rows.take cut) x.1 (full D &&& x.2.2))
    (fun p _ => frontR n s (edge n s (rows.take cut ++ rows.drop cut)) (rows.drop cut) p (Nat.sub 2 p) (rows.take cut) x.1 (full D &&& x.2.2))
    (b - x.2.1) : Bool) = true := ok
  generalize b - x.2.1 = q at ok ⊢
  cases q with
  | zero => exact front_zero 3 _ _ _ (walkR_ok 2 _ _ _ (fun _ h => h) ok)
  | succ p =>
    rw [show 3 - (p+1) = 2 - p by omega]
    exact frontR_ok (fun y h => List.mem_append_right _ h) (2-p) _ _ _ (fun y h => List.mem_append_left _ h) ok

theorem slab_strips {b cut : ℕ} {rows small : List Ticket} {D : Board} {start k : ℕ}
    (ok : slabS b cut rows small (full D) start k = true) : slab b cut rows small D start k = true := by
  apply List.all_eq_true.mpr
  intro x hx
  exact shortR_ok ((allR_iff _ _).mp ok x hx)
end EFL13M33Three.QuadNine.Stripe3.Strips
