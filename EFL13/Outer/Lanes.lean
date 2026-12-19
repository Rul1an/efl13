module
public import EFL13.Outer.Small
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
/-!
# Alle schakels van een ouder tegelijk controleren

`fastParent` controleert de schakels een voor een. Hier staan ze naast elkaar in stroken van
224 bits van een getal, zodat een bewerking op getallen alle schakels tegelijk controleert.
`lanes` bewijst dat wie deze controle doorstaat, ook `fastParent` doorstaat.
-/
@[expose] public section
/-! Deel 0: dezelfde opsomming als `gen`, maar alleen langs beschikbare punten. -/
namespace EFLTable.Lanes

noncomputable def masks (rep : List Nat) : Nat :=
  List.rec 0 (fun i _ r => Nat.lor (Nat.shiftLeft (Nat.land (Nat.xor 8191 (adj rep i)) 8191) (Nat.mul 13 i)) r) [0,1,2,3,4,5,6,7,8,9,10,11,12]

noncomputable def go (M : Nat) (f : Nat) : Nat → Nat → Nat → List Nat → List Nat :=
  Nat.rec (fun k _ p t => Nat.rec (p :: t) (fun _ _ => t) k)
    (fun _ r k a p t => Nat.rec (p :: t) (fun k' _ =>
      Bool.rec
        (r (Nat.succ k') (Nat.sub a (Nat.pow 2 (Nat.log2 a))) p
          (r k' (Nat.land (Nat.sub a (Nat.pow 2 (Nat.log2 a))) (Nat.land (Nat.shiftRight M (Nat.mul 13 (Nat.log2 a))) 8191))
            (Nat.add p (Nat.pow 2 (Nat.log2 a))) t))
        t (Nat.beq a 0)) k) f

theorem gen_zero (rep : List Nat) (n a : Nat) : gen rep n 0 a = [0] := by cases n <;> rfl

theorem gen_short (rep : List Nat) : ∀ n k a, n < k → gen rep n k a = []
  | 0, k+1, a, _ => rfl
  | n+1, k+1, a, h => by
    rw [gen, ite_eq_right (by omega), gen_short rep n k _ (by omega)]; simp

theorem gen_succ (rep : List Nat) (n k a : Nat) : gen rep (n+1) (k+1) a = gen rep n (k+1) a ++
    (if a.testBit n = true then (gen rep n k (a &&& (8191 ^^^ adj rep n))).map (· + 2^n) else []) := by
  rw [gen]
  split
  · rfl
  · rw [gen_short rep n (k+1) a (by omega)]

/-- alleen de bits onder `n` tellen -/
theorem gen_low (rep : List Nat) : ∀ n k a b, (∀ j, j < n → a.testBit j = b.testBit j) → gen rep n k a = gen rep n k b
  | n, 0, a, b, _ => by rw [gen_zero, gen_zero]
  | 0, k+1, a, b, _ => rfl
  | n+1, k+1, a, b, h => by
    rw [gen_succ, gen_succ, gen_low rep n (k+1) a b (fun j hj => h j (by omega)), h n (by omega),
      gen_low rep n k (a &&& (8191 ^^^ adj rep n)) (b &&& (8191 ^^^ adj rep n)) (fun j hj => by
        rw [Nat.testBit_and, Nat.testBit_and, h j (by omega)])]

theorem gen_up (rep : List Nat) (k a : Nat) {m : Nat} (n : Nat) (h : m ≤ n) (ha : a < 2^m) : gen rep n k a = gen rep m k a := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    cases k with
    | zero => rw [gen_zero, gen_zero]
    | succ k =>
      have : a.testBit n = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hn))
      rw [gen_succ, this, ih]; simp

theorem mask_bit (v : Nat → Nat) (h j : Nat) (hj : j < 13) : ∀ l : List Nat,
    (List.rec 0 (fun i _ r => Nat.lor (Nat.shiftLeft (Nat.land (v i) 8191) (Nat.mul 13 i)) r) l : Nat).testBit (13*h+j) =
      (decide (h ∈ l) && (v h).testBit j)
  | [] => by simp
  | i :: l => by
    change (((v i &&& 8191) <<< (13*i)) ||| (List.rec 0 (fun i _ r => Nat.lor (Nat.shiftLeft (Nat.land (v i) 8191) (Nat.mul 13 i)) r) l : Nat)).testBit _ = _
    rw [Nat.testBit_or, mask_bit v h j hj l, Nat.testBit_shiftLeft, Nat.testBit_and,
      show (8191:Nat) = 2^13-1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases e : h = i
    · subst e
      simp [hj]
    · have : (decide (13*h+j ≥ 13*i) && ((v i).testBit (13*h+j-13*i) && decide (13*h+j-13*i < 13))) = false := by
        by_cases g : 13*h+j ≥ 13*i
        · have : ¬ 13*h+j-13*i < 13 := by omega
          simp [this]
        · simp [g]
      rw [this]; simp [e]

theorem mask_get (rep : List Nat) (h : Nat) (hh : h < 13) (j : Nat) (hj : j < 13) :
    (Nat.land (Nat.shiftRight (masks rep) (Nat.mul 13 h)) 8191).testBit j = (8191 ^^^ adj rep h).testBit j := by
  change ((masks rep >>> (13*h)) &&& 8191).testBit j = _
  have m : h ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have b := mask_bit (fun i => Nat.xor 8191 (adj rep i)) h j hj [0,1,2,3,4,5,6,7,8,9,10,11,12]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (8191:Nat) = 2^13-1 from rfl, Nat.testBit_two_pow_sub_one]
  refine (congrArg (· && decide (j < 13)) b).trans ?_
  simp only [m, hj, decide_true, Bool.true_and, Bool.and_true]
  rfl

theorem go_eq (rep : List Nat) : ∀ f k a p t, f ≤ 13 → a < 2^f →
    go (masks rep) f k a p t = (gen rep f k a).map (p + ·) ++ t := by
  intro f
  induction f with
  | zero =>
    intro k a p t _ _
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ f ih =>
    intro k a p t hf ha
    cases k with
    | zero => rw [gen_zero]; rfl
    | succ k =>
      rcases Nat.eq_zero_or_pos a with rfl | pos
      · rw [gen_up rep (k+1) 0 (m := 0) (f+1) (by omega) (by decide)]; rfl
      · let h := Nat.log2 a
        have lo : 2^h ≤ a := Nat.log2_self_le (by omega)
        have hi : a < 2^(h+1) := Nat.lt_log2_self
        have hf' : h ≤ f := by
          by_contra no
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show f+1 ≤ h by omega)
          omega
        have small : a - 2^h < 2^h := by rw [Nat.pow_succ] at hi; omega
        have bit : a.testBit h = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (k := 1) (by omega) (by rw [Nat.pow_succ] at hi; omega)]; rfl
        have same : ∀ j, j < h → (a - 2^h).testBit j = a.testBit j := by
          intro j hj
          conv_rhs => rw [show a = 2^h * 1 + (a - 2^h) by omega]
          rw [Nat.testBit_two_pow_mul_add _ small]; simp [hj]
        have step : go (masks rep) (f+1) (k+1) a p t =
            go (masks rep) f (k+1) (a - 2^h) p (go (masks rep) f k ((a - 2^h) &&&
              (Nat.land (Nat.shiftRight (masks rep) (Nat.mul 13 h)) 8191)) (p + 2^h) t) := by
          have : Nat.beq a 0 = false := by cases a with | zero => omega | succ a => rfl
          change (Bool.rec _ t (Nat.beq a 0) : List Nat) = _
          rw [this]; rfl
        have big : 2^h ≤ 2^f := Nat.pow_le_pow_right (by decide) hf'
        have small2 := Nat.lt_of_le_of_lt (Nat.and_le_left : (a - 2^h) &&&
              (Nat.land (Nat.shiftRight (masks rep) (Nat.mul 13 h)) 8191) ≤ a - 2^h) small
        rw [step, ih _ _ _ _ (by omega) (by omega), ih _ _ _ _ (by omega) (by omega),
          gen_up rep (k+1) a (m := h+1) (f+1) (by omega) hi, gen_succ, bit, gen_up rep (k+1) _ f hf' small,
          gen_up rep k _ f hf' small2, gen_low rep h (k+1) _ a same,
          gen_low rep h k _ (a &&& (8191 ^^^ adj rep h)) (fun j hj => by
            rw [Nat.testBit_and, Nat.testBit_and, same j hj, mask_get rep h (by omega) j (by omega)])]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm (2^h)]

/-- de snelle opsomming is gelijk aan de oude -/
theorem go_gen (rep : List Nat) (len : Nat) : go (masks rep) 13 len 8191 0 [] = gen rep 13 len 8191 := by
  rw [go_eq rep 13 len 8191 0 [] (le_refl _) (by decide)]; simp
end EFLTable.Lanes

/-! Deel 1: stroken van 224 bits. Een lijst waarden staat als één getal `pk f l`. -/
namespace EFLTable.Lanes
section
variable {X : Type}

noncomputable def pk (f : X → Nat) (l : List X) : Nat :=
  List.rec 0 (fun x _ r => Nat.add (f x) (Nat.shiftLeft r 224)) l

theorem pk_nil (f : X → Nat) : pk f [] = 0 := rfl
theorem pk_cons (f : X → Nat) (x : X) (l : List X) : pk f (x :: l) = 2^224 * pk f l + f x := by
  change f x + (pk f l <<< 224) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem low {a : Nat} (A : Nat) (ha : a < 2^224) (j : Nat) :
    (2^224 * A + a).testBit j = if j < 224 then a.testBit j else A.testBit (j - 224) :=
  Nat.testBit_two_pow_mul_add A ha j

theorem pk_congr {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, f x = g x) : pk f l = pk g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pk_cons, pk_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem pk_inj {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^224) (hg : ∀ x ∈ l, g x < 2^224)
    (h : pk f l = pk g l) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [pk_cons, pk_cons] at h
    have a := hf x (by simp)
    have b := hg x (by simp)
    have e : f x = g x := by
      have t : (2^224 * pk f l + f x) % 2^224 = (2^224 * pk g l + g x) % 2^224 := by rw [h]
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at t
    have t : pk f l = pk g l := by
      rw [e] at h
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel h)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact e
    · exact ih (fun z hz => hf z (by simp [hz])) (fun z hz => hg z (by simp [hz])) t y hy

theorem pk_add (f g : X → Nat) (l : List X) : Nat.add (pk f l) (pk g l) = pk (fun x => f x + g x) l := by
  change pk f l + pk g l = _
  induction l with
  | nil => rfl
  | cons x l ih => rw [pk_cons, pk_cons, pk_cons, ← ih]; ring

theorem pk_mul (f : X → Nat) (c : Nat) (l : List X) : Nat.mul (pk f l) c = pk (fun x => f x * c) l := by
  change pk f l * c = _
  induction l with
  | nil => simp [pk_nil]
  | cons x l ih => rw [pk_cons, pk_cons, ← ih]; ring

theorem pk_shl (f : X → Nat) (c : Nat) (l : List X) :
    Nat.shiftLeft (pk f l) c = pk (fun x => f x * 2^c) l := by
  change pk f l <<< c = _
  rw [Nat.shiftLeft_eq]
  exact pk_mul f (2^c) l

theorem pk_le {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, g x ≤ f x) : pk g l ≤ pk f l := by
  induction l with
  | nil => exact le_refl _
  | cons x l ih =>
    rw [pk_cons, pk_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih fun y hy => h y (by simp [hy]))) (h x (by simp))

theorem pk_sub {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, g x ≤ f x) :
    Nat.sub (pk f l) (pk g l) = pk (fun x => f x - g x) l := by
  change pk f l - pk g l = _
  induction l with
  | nil => rfl
  | cons x l ih =>
    have a := h x (by simp)
    have t : ∀ y ∈ l, g y ≤ f y := fun y hy => h y (by simp [hy])
    have b := pk_le t
    rw [pk_cons, pk_cons, pk_cons, ← ih t, Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^224) b
    omega

theorem pk_bit (op : Nat → Nat → Nat) (b : Bool → Bool → Bool)
    (hop : ∀ x y j, (op x y).testBit j = b (x.testBit j) (y.testBit j)) (h0 : op 0 0 = 0)
    (hlt : ∀ x y, x < 2^224 → y < 2^224 → op x y < 2^224)
    {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^224) (hg : ∀ x ∈ l, g x < 2^224) :
    op (pk f l) (pk g l) = pk (fun x => op (f x) (g x)) l := by
  induction l with
  | nil => exact h0
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy]))]
    apply Nat.eq_of_testBit_eq
    intro j
    have a := hf x (by simp)
    have c := hg x (by simp)
    rw [hop, low _ a, low _ c, low _ (hlt _ _ a c)]
    split <;> rw [hop]

theorem pk_land {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^224) (hg : ∀ x ∈ l, g x < 2^224) :
    Nat.land (pk f l) (pk g l) = pk (fun x => f x &&& g x) l :=
  pk_bit (fun x y => x &&& y) (· && ·) (fun _ _ _ => Nat.testBit_and ..) rfl
    (fun _ _ a _ => Nat.lt_of_le_of_lt Nat.and_le_left a) hf hg

theorem pk_lor {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^224) (hg : ∀ x ∈ l, g x < 2^224) :
    Nat.lor (pk f l) (pk g l) = pk (fun x => f x ||| g x) l :=
  pk_bit (fun x y => x ||| y) (· || ·) (fun _ _ _ => Nat.testBit_or ..) rfl
    (fun _ _ a b => Nat.or_lt_two_pow a b) hf hg

theorem pk_xor {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^224) (hg : ∀ x ∈ l, g x < 2^224) :
    Nat.xor (pk f l) (pk g l) = pk (fun x => f x ^^^ g x) l :=
  pk_bit (fun x y => x ^^^ y) (· ^^ ·) (fun _ _ _ => Nat.testBit_xor ..) rfl
    (fun _ _ a b => Nat.xor_lt_two_pow a b) hf hg

/-- Een veld uitlezen: schuiven en maskeren, in alle stroken tegelijk. -/
theorem pk_field {f : X → Nat} {l : List X} (s c : Nat) (hs : s ≤ 224) (hc : c < 2^(224 - s))
    (hf : ∀ x ∈ l, f x < 2^224) :
    Nat.land (Nat.shiftRight (pk f l) s) (pk (fun _ => c) l) = pk (fun x => (f x >>> s) &&& c) l := by
  change (pk f l >>> s) &&& _ = _
  have c' : c < 2^224 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  induction l with
  | nil => simp [pk_nil]
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih fun y hy => hf y (by simp [hy])]
    apply Nat.eq_of_testBit_eq
    intro j
    have a := hf x (by simp)
    have r : (f x >>> s) &&& c < 2^224 := Nat.lt_of_le_of_lt Nat.and_le_right c'
    rw [Nat.testBit_and, Nat.testBit_shiftRight, low _ a, low _ c', low _ r]
    by_cases h : j < 224
    · simp only [h, ite_true, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases h2 : s + j < 224
      · simp [h2]
      · have : c.testBit j = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · simp only [h, ite_false, show ¬ s + j < 224 by omega, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [show s + j - 224 = s + (j - 224) by omega]
end
end EFLTable.Lanes

/-! Deel 2: de controle op hele stroken, en wat die per schakel betekent. -/
namespace EFLTable.Lanes
section
variable {X : Type}

/-- `v` stelt de functie `f` voor op de lijst `l`, met waarden onder `2^224`. -/
def Is (l : List X) (v : Nat) (f : X → Nat) : Prop := v = pk f l ∧ ∀ x ∈ l, f x < 2^224

theorem Is.of {l : List X} (f : X → Nat) (h : ∀ x ∈ l, f x < 2^224) : Is l (pk f l) f := ⟨rfl, h⟩

theorem Is.eq {l : List X} {v w : Nat} {f g : X → Nat} (a : Is l v f) (b : Is l w g) (h : v = w) :
    ∀ x ∈ l, f x = g x := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact pk_inj hf hg h

theorem Is.land {l : List X} {v w : Nat} {f g : X → Nat} (a : Is l v f) (b : Is l w g) :
    Is l (Nat.land v w) (fun x => f x &&& g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_land hf hg, fun x hx => Nat.lt_of_le_of_lt Nat.and_le_left (hf x hx)⟩

theorem Is.lor {l : List X} {v w : Nat} {f g : X → Nat} (a : Is l v f) (b : Is l w g) :
    Is l (Nat.lor v w) (fun x => f x ||| g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_lor hf hg, fun x hx => Nat.or_lt_two_pow (hf x hx) (hg x hx)⟩

theorem Is.xor {l : List X} {v w : Nat} {f g : X → Nat} (a : Is l v f) (b : Is l w g) :
    Is l (Nat.xor v w) (fun x => f x ^^^ g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_xor hf hg, fun x hx => Nat.xor_lt_two_pow (hf x hx) (hg x hx)⟩

theorem Is.add {l : List X} {v w : Nat} {f g : X → Nat} (a : Is l v f) (b : Is l w g)
    (h : ∀ x ∈ l, f x + g x < 2^224) : Is l (Nat.add v w) (fun x => f x + g x) := by
  obtain ⟨rfl, _⟩ := a
  obtain ⟨rfl, _⟩ := b
  exact ⟨pk_add .., h⟩

theorem Is.sub {l : List X} {v w : Nat} {f g : X → Nat} (a : Is l v f) (b : Is l w g)
    (h : ∀ x ∈ l, g x ≤ f x) : Is l (Nat.sub v w) (fun x => f x - g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, _⟩ := b
  exact ⟨pk_sub h, fun x hx => Nat.lt_of_le_of_lt (Nat.sub_le ..) (hf x hx)⟩

theorem Is.mul {l : List X} {v : Nat} {f : X → Nat} (c : Nat) (a : Is l v f)
    (h : ∀ x ∈ l, f x * c < 2^224) : Is l (Nat.mul v c) (fun x => f x * c) := by
  obtain ⟨rfl, _⟩ := a
  exact ⟨pk_mul .., h⟩

theorem Is.shl {l : List X} {v : Nat} {f : X → Nat} (c : Nat) (a : Is l v f)
    (h : ∀ x ∈ l, f x * 2^c < 2^224) : Is l (Nat.shiftLeft v c) (fun x => f x * 2^c) := by
  obtain ⟨rfl, _⟩ := a
  exact ⟨pk_shl .., h⟩

/-- `o` heeft een 1 in elke strook. -/
theorem Is.const {l : List X} {o : Nat} (ho : Is l o (fun _ => 1)) (c : Nat) (hc : c < 2^224) :
    Is l (Nat.mul o c) (fun _ => c) := by
  have := ho.mul c (by intro _ _; omega)
  simpa using this

theorem Is.field {l : List X} {v m : Nat} {f : X → Nat} (s c : Nat) (hs : s ≤ 224) (hc : c < 2^(224-s))
    (a : Is l v f) (hm : Is l m (fun _ => c)) :
    Is l (Nat.land (Nat.shiftRight v s) m) (fun x => (f x >>> s) &&& c) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, _⟩ := hm
  exact ⟨pk_field s c hs hc hf, fun x _ => Nat.lt_of_le_of_lt Nat.and_le_right
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))⟩

/-! Vouwen over een gewone lijst van posities. -/
noncomputable def orL {Y : Type} (f : Y → Nat) (l : List Y) : Nat := List.rec 0 (fun a _ r => Nat.lor (f a) r) l
noncomputable def addL {Y : Type} (f : Y → Nat) (l : List Y) : Nat := List.rec 0 (fun a _ r => Nat.add (f a) r) l
noncomputable def andL {Y : Type} (o : Nat) (f : Y → Nat) (l : List Y) : Nat := List.rec o (fun a _ r => Nat.land (f a) r) l
noncomputable def allL {Y : Type} (p : Y → Bool) (l : List Y) : Bool := List.rec true (fun a _ r => Bool.rec false r (p a)) l

theorem allL_iff {Y : Type} (p : Y → Bool) (l : List Y) : allL p l = true ↔ ∀ y ∈ l, p y = true := by
  induction l with
  | nil => simp [show allL p [] = true from rfl]
  | cons a l ih =>
    change (Bool.rec false (allL p l) (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

theorem zero_is (l : List X) : Is l 0 (fun _ => 0) := by
  refine ⟨?_, by simp⟩
  induction l with
  | nil => rfl
  | cons x l ih => rw [pk_cons, ← ih]; norm_num

theorem orL_is {Y : Type} {l : List X} {V : Y → Nat} {f : Y → X → Nat} (ys : List Y)
    (h : ∀ y ∈ ys, Is l (V y) (f y)) : Is l (orL V ys) (fun x => orL (fun y => f y x) ys) := by
  induction ys with
  | nil => exact zero_is l
  | cons y ys ih => exact (h y (by simp)).lor (ih fun z hz => h z (by simp [hz]))

theorem andL_is {Y : Type} {l : List X} {o : Nat} (ho : Is l o (fun _ => 1)) {V : Y → Nat} {f : Y → X → Nat}
    (ys : List Y) (h : ∀ y ∈ ys, Is l (V y) (f y)) : Is l (andL o V ys) (fun x => andL 1 (fun y => f y x) ys) := by
  induction ys with
  | nil => exact ho
  | cons y ys ih => exact (h y (by simp)).land (ih fun z hz => h z (by simp [hz]))

/-! Een nibble `d < 16` omzetten in `2^d`. -/
noncomputable def hotStep (o F x d b s : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft x s) (Nat.mul (Nat.land (Nat.shiftRight d b) o) F))
    (Nat.land x (Nat.mul (Nat.xor (Nat.land (Nat.shiftRight d b) o) o) F))
noncomputable def hot (o d : Nat) : Nat :=
  hotStep o 65535 (hotStep o 65535 (hotStep o 65535 (hotStep o 65535 o d 0 1) d 1 2) d 2 4) d 3 8

theorem hot_one : ∀ d < 16, hot 1 d = 2^d := by decide +kernel

theorem hotStep_is {l : List X} {o x d : Nat} {f g : X → Nat} (b s : Nat) (hb : b ≤ 3) (hs : s ≤ 8)
    (ho : Is l o (fun _ => 1)) (hx : Is l x f) (hd : Is l d g) (small : ∀ y ∈ l, f y < 2^16) :
    Is l (hotStep o 65535 x d b s) (fun y => hotStep 1 65535 (f y) (g y) b s) ∧
      ∀ y ∈ l, hotStep 1 65535 (f y) (g y) b s < 2^16 := by
  have t : Is l (Nat.land (Nat.shiftRight d b) o) (fun y => (g y >>> b) &&& 1) :=
    hd.field b 1 (by omega) (Nat.one_lt_two_pow (by omega)) ho
  have le (y : X) : (g y >>> b) &&& 1 ≤ 1 := Nat.and_le_right
  have le' (y : X) : ((g y >>> b) &&& 1) ^^^ 1 < 2 := Nat.xor_lt_two_pow (n := 1) (by have := le y; omega) (by decide)
  have a := t.mul 65535 (by intro y _; have := le y; omega)
  have c := (t.xor ho).mul 65535 (by intro y _; have := le' y; omega)
  have e := hx.shl s (by
    intro y hy
    have := small y hy
    calc f y * 2^s < 2^16 * 2^s := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos s)
      _ = 2^(16+s) := by rw [Nat.pow_add]
      _ ≤ 2^224 := Nat.pow_le_pow_right (by decide) (by omega))
  have r := (e.land a).lor (hx.land c)
  have eq (y : X) : hotStep 1 65535 (f y) (g y) b s =
      (f y * 2^s &&& ((g y >>> b) &&& 1) * 65535) ||| (f y &&& (((g y >>> b) &&& 1) ^^^ 1) * 65535) := by
    rw [← Nat.shiftLeft_eq]; rfl
  refine ⟨by simp only [eq]; exact r, fun y hy => ?_⟩
  rw [eq]
  refine Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right ?_) (Nat.lt_of_le_of_lt Nat.and_le_left (small y hy))
  have := le y; omega

theorem hot_is {l : List X} {o d : Nat} {g : X → Nat} (ho : Is l o (fun _ => 1)) (hd : Is l d g)
    (hg : ∀ x ∈ l, g x < 16) : Is l (hot o d) (fun x => 2^(g x)) := by
  obtain ⟨a, a'⟩ := hotStep_is 0 1 (by decide) (by decide) ho ho hd (by intros; decide)
  obtain ⟨b, b'⟩ := hotStep_is 1 2 (by decide) (by decide) ho a hd a'
  obtain ⟨c, c'⟩ := hotStep_is 2 4 (by decide) (by decide) ho b hd b'
  obtain ⟨e, _⟩ := hotStep_is 3 8 (by decide) (by decide) ho c hd c'
  refine ⟨e.1.trans (pk_congr fun x hx => hot_one _ (hg x hx)), fun x hx => ?_⟩
  exact Nat.pow_lt_pow_right (by decide) (by have := hg x hx; omega)

/-- 1 als twee maskers verschillen, anders 0. -/
noncomputable def ne (o m u v : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.add (Nat.xor u v) m) 13) o
theorem ne_is {l : List X} {o m u v : Nat} {f g : X → Nat} (ho : Is l o (fun _ => 1)) (hm : Is l m (fun _ => 8191))
    (hu : Is l u f) (hv : Is l v g) (hf : ∀ x ∈ l, f x < 2^13) (hg : ∀ x ∈ l, g x < 2^13) :
    Is l (ne o m u v) (fun x => ne 1 8191 (f x) (g x)) := by
  have b : ∀ x ∈ l, f x ^^^ g x < 2^13 := fun x hx => Nat.xor_lt_two_pow (hf x hx) (hg x hx)
  exact ((hu.xor hv).add hm (by intro x hx; have := b x hx; omega)).field 13 1 (by decide) (by decide) ho

theorem ne_zero {u v : Nat} (hu : u < 2^13) (hv : v < 2^13) : ne 1 8191 u v = 0 ↔ u = v := by
  have b : u ^^^ v < 2^13 := Nat.xor_lt_two_pow hu hv
  change (((u ^^^ v) + 8191) >>> 13) &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have : u ^^^ v = 0 ↔ u = v := by
    constructor
    · intro h
      have := congrArg (· ^^^ v) h
      simpa [Nat.xor_assoc] using this
    · rintro rfl
      exact Nat.xor_self u
  rw [← this]
  omega
theorem ne_le (u v : Nat) : ne 1 8191 u v ≤ 1 := Nat.and_le_right

theorem andL_zero {Y : Type} (f : Y → Nat) (ys : List Y) (le : ∀ y ∈ ys, f y ≤ 1) (h : andL 1 f ys = 0) :
    ∃ y ∈ ys, f y = 0 := by
  induction ys with
  | nil => exact absurd (show (1 : Nat) = 0 from h) (by decide)
  | cons y ys ih =>
    change f y &&& andL 1 f ys = 0 at h
    have a := le y (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a with e | e
    · exact ⟨y, by simp, e⟩
    · rw [e, Nat.one_and_eq_mod_two] at h
      have small : andL 1 f ys ≤ 1 := by
        clear h ih
        induction ys with
        | nil => exact le_refl _
        | cons z zs ih => exact Nat.le_trans Nat.and_le_left (le z (by simp))
      obtain ⟨z, hz, k⟩ := ih (fun z hz => le z (by simp [hz])) (by omega)
      exact ⟨z, by simp [hz], k⟩
end
end EFLTable.Lanes

/-! Deel 3: één ouder met al zijn schakels. Een element `x` is (nieuwe lijn `S`, schakel `k`). -/
namespace EFLTable.Lanes
section
variable {X : Type}
abbrev E := Nat × Nat
def i13 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]

noncomputable def get (t : Tab) : Nat → Nat :=
  Tab.rec (fun c _ _ => c) (fun _ _ l r j => Bool.rec (r (Nat.shiftRight j 1)) (l (Nat.shiftRight j 1)) (Nat.beq (Nat.land j 1) 0)) t

theorem get_eq (t : Tab) : ∀ j, get t j = t.get j := by
  induction t with
  | leaf c d => intro j; rfl
  | node l r hl hr =>
    intro j
    change (Bool.rec (get r (j >>> 1)) (get l (j >>> 1)) (Nat.beq (j &&& 1) 0) : Nat) = _
    rw [hl, hr, Tab.get, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simp [h]
    · rw [h]; rfl

/-- beeld van een vaste lijst punten, gegeven de 2-machten `A i` -/
noncomputable def child (A : Nat → Nat) (S m o : Nat) : Nat :=
  orL (fun i => Nat.land (A i) (Nat.mul (Nat.land (Nat.shiftRight S i) o) 8191)) i13
noncomputable def fld (C m s : Nat) : Nat := Nat.land (Nat.shiftRight C (Nat.mul 13 s)) m

/-- alle toetsen op getallen met stroken; `ts` = 0,1,…,aantal doelmaskers-1, `R` = de vaste lijnen als puntenlijsten -/
noncomputable def test (o K S C : Nat) (ts : List Nat) (R : List (List Nat)) : Bool :=
  let m := Nat.mul o 8191
  let A := fun i => hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15))
  let V := child A S m o :: R.map (fun r => orL A r)
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (allL (fun s => Nat.beq (andL o (fun v => ne o m (fld C m s) v) V) 0) ts)
    (allL (fun s => Nat.beq (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (fld C m s) m) (fld C m (Nat.pred s))) 13) o) o) ts.tail))
    (Nat.beq (Nat.land (Nat.shiftRight (Nat.add (fld C m 0) m) 13) o) o))
    (Nat.beq (addL (fun s => Nat.shiftLeft (fld C m s) (Nat.mul 13 s)) ts) C))
    (Nat.beq (orL A i13) m)

/-- wat de toets per schakel betekent -/
structure Good (ts : List Nat) (R : List (List Nat)) (S k c : Nat) : Prop where
  all : orL (fun i => 2^((k >>> (4*i)) &&& 15)) i13 = 8191
  sum : addL (fun s => ((c >>> (13*s)) &&& 8191) * 2^(13*s)) ts = c
  first : 1 ≤ c &&& 8191
  up : ∀ s ∈ ts.tail, (c >>> (13*(s-1))) &&& 8191 < (c >>> (13*s)) &&& 8191
  hit : ∀ s ∈ ts, (c >>> (13*s)) &&& 8191 ∈
    orL (fun i => 2^((k >>> (4*i)) &&& 15) &&& ((S >>> i) &&& 1) * 8191) i13 ::
      R.map (fun r => orL (fun i => 2^((k >>> (4*i)) &&& 15)) r)

theorem and3 {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by
  cases b <;> simp_all

theorem orL_lt {Y : Type} {n : Nat} {f : Y → Nat} (ys : List Y) (h : ∀ y ∈ ys, f y < 2^n) : orL f ys < 2^n := by
  induction ys with
  | nil => exact Nat.two_pow_pos n
  | cons y ys ih => exact Nat.or_lt_two_pow (h y (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem addL_is {Y : Type} {l : List X} {V : Y → Nat} {f : Y → X → Nat} (ys : List Y)
    (h : ∀ y ∈ ys, Is l (V y) (f y)) (b : ∀ x ∈ l, addL (fun y => f y x) ys < 2^224) :
    Is l (addL V ys) (fun x => addL (fun y => f y x) ys) := by
  induction ys with
  | nil => exact zero_is l
  | cons y ys ih =>
    have t : ∀ x ∈ l, addL (fun y => f y x) ys < 2^224 := fun x hx =>
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (b x hx)
    exact (h y (by simp)).add (ih (fun z hz => h z (by simp [hz])) t) b

theorem sum_lt (c : Nat → Nat) (hc : ∀ s, c s ≤ 8191) (n a : Nat) :
    addL (fun s => c s * 2^(13*s)) (List.range' a n) * 1 + 2^(13*a) ≤ 2^(13*(a+n)) := by
  induction n generalizing a with
  | zero =>
    rw [show addL (fun s => c s * 2^(13*s)) (List.range' a 0) = 0 from rfl]; simp
  | succ n ih =>
    have i := ih (a+1)
    have e : addL (fun s => c s * 2^(13*s)) (List.range' a (n+1)) =
        c a * 2^(13*a) + addL (fun s => c s * 2^(13*s)) (List.range' (a+1) n) := rfl
    have p : 2^(13*(a+1)) = 8192 * 2^(13*a) := by rw [Nat.mul_add, Nat.pow_add]; ring
    have q := Nat.mul_le_mul_right (2^(13*a)) (hc a)
    rw [show a + (n+1) = a+1+n by omega, e]
    omega

theorem andL_cons {Y : Type} (o : Nat) (f : Y → Nat) (a : Y) (l : List Y) :
    andL o f (a :: l) = Nat.land (f a) (andL o f l) := rfl

theorem top {u : Nat} (h : (u >>> 13) &&& 1 = 1) : 8192 ≤ u := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h
  omega

theorem test_good {l : List E} {o : Nat} {s c : E → Nat} {K S C : Nat} (n : Nat) (hn : n ≤ 16) (R : List (List Nat))
    (hR : ∀ r ∈ R, ∀ i ∈ r, i < 13) (ho : Is l o (fun _ => 1)) (k : E → Nat) (hK : Is l K k) (hS : Is l S s) (hC : Is l C c)
    (h : test o K S C (List.range' 0 n) R = true) (pos : 0 < n) : ∀ x ∈ l, Good (List.range' 0 n) R (s x) (k x) (c x) := by
  obtain ⟨h1, h⟩ := and3 h
  obtain ⟨h2, h⟩ := and3 h
  obtain ⟨h3, h⟩ := and3 h
  obtain ⟨h4, h5⟩ := and3 h
  rw [allL_iff] at h4 h5
  have hm := ho.const 8191 (by decide)
  have A (i : Nat) (hi : i < 13) : Is l (hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15)))
      (fun x => 2^((k x >>> (4*i)) &&& 15)) :=
    hot_is ho (hK.field (4*i) 15 (by omega) (Nat.lt_of_lt_of_le (by decide : 15 < 2^4)
      (Nat.pow_le_pow_right (by decide) (by omega))) (ho.const 15 (by decide)))
      (fun x _ => Nat.lt_succ_of_le Nat.and_le_right)
  have T (t : Nat) (ht : t < n) : Is l (fld C (Nat.mul o 8191) t) (fun x => (c x >>> (13*t)) &&& 8191) :=
    hC.field (13*t) 8191 (by omega) (Nat.lt_of_lt_of_le (by decide : 8191 < 2^13)
      (Nat.pow_le_pow_right (by decide) (by omega))) hm
  have Tl (t : Nat) (x : E) : (c x >>> (13*t)) &&& 8191 ≤ 8191 := Nat.and_le_right
  have g13 : ∀ i ∈ i13, i < 13 := by decide
  have all := (orL_is i13 fun i hi => A i (g13 i hi)).eq hm (Nat.eq_of_beq_eq_true h1)
  have bound (x : E) : addL (fun t => ((c x >>> (13*t)) &&& 8191) * 2^(13*t)) (List.range' 0 n) < 2^224 := by
    have a := sum_lt (fun t => (c x >>> (13*t)) &&& 8191) (fun t => Tl t x) n 0
    have b : 2^(13*(0+n)) ≤ 2^224 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have mem (t : Nat) (ht : t ∈ List.range' 0 n) : t < n := by simpa using ht
  have sum := (addL_is (List.range' 0 n) (fun t ht => (T t (mem t ht)).shl (13*t) (by
    intro x _
    have a := Tl t x
    have b : 2^(13*t) * 8192 ≤ 2^224 := by
      rw [show (8192 : Nat) = 2^13 from rfl, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := mem t ht; omega)
    have d := Nat.mul_le_mul_right (2^(13*t)) a
    have := Nat.two_pow_pos (13*t)
    omega)) (fun x _ => bound x)).eq hC (Nat.eq_of_beq_eq_true h2)
  have first := (((T 0 pos).add hm (by intro x _; have := Tl 0 x; omega)).field 13 1 (by decide) (by decide) ho).eq
    ho (Nat.eq_of_beq_eq_true h3)
  -- beelden
  have ch : Is l (child (fun i => hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15))) S (Nat.mul o 8191) o)
      (fun x => orL (fun i => 2^((k x >>> (4*i)) &&& 15) &&& ((s x >>> i) &&& 1) * 8191) i13) :=
    orL_is i13 fun i hi => (A i (g13 i hi)).land ((hS.field i 1 (by have := g13 i hi; omega)
      (Nat.one_lt_two_pow (by have := g13 i hi; omega)) ho).mul 8191 (by
        intro x _
        have : (s x >>> i) &&& 1 ≤ 1 := Nat.and_le_right
        omega))
  have small (x : E) (hx : x ∈ l) (i : Nat) (hi : i < 13) : 2^((k x >>> (4*i)) &&& 15) < 2^13 := by
    have e := all x hx
    have bit : (orL (fun i => 2^((k x >>> (4*i)) &&& 15)) i13).testBit ((k x >>> (4*i)) &&& 15) = true := by
      have gen : ∀ ys : List Nat, i ∈ ys → (orL (fun i => 2^((k x >>> (4*i)) &&& 15)) ys).testBit ((k x >>> (4*i)) &&& 15) = true := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ih =>
          intro hy
          change (2^((k x >>> (4*y)) &&& 15) ||| orL _ ys).testBit _ = true
          rw [Nat.testBit_or]
          rcases List.mem_cons.mp hy with rfl | hy
          · simp [Nat.testBit_two_pow_self]
          · simp [ih hy]
      exact gen i13 (by simp only [i13, List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [e] at bit
    have : (k x >>> (4*i)) &&& 15 < 13 := by
      by_contra no
      have : (8191 : Nat).testBit ((k x >>> (4*i)) &&& 15) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 8191 < 2^13) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this] at bit
    exact Nat.pow_lt_pow_right (by decide) this
  let VF : Option (List Nat) → Nat := fun y => y.elim
    (child (fun i => hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15))) S (Nat.mul o 8191) o)
    (fun r => orL (fun i => hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15))) r)
  let IF : Option (List Nat) → E → Nat := fun y x => y.elim
    (orL (fun i => 2^((k x >>> (4*i)) &&& 15) &&& ((s x >>> i) &&& 1) * 8191) i13)
    (fun r => orL (fun i => 2^((k x >>> (4*i)) &&& 15)) r)
  let Y : List (Option (List Nat)) := none :: R.map some
  have hV (y) (hy : y ∈ Y) : Is l (VF y) (IF y) := by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ch
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact orL_is r fun i hi => A i (hR r hr i hi)
  have bV (y) (hy : y ∈ Y) (x) (hx : x ∈ l) : IF y x < 2^13 := by
    rcases List.mem_cons.mp hy with rfl | hy
    · refine orL_lt (n := 13) (f := fun i => 2^((k x >>> (4*i)) &&& 15) &&& ((s x >>> i) &&& 1) * 8191) i13 ?_
      intro i hi
      exact Nat.lt_of_le_of_lt Nat.and_le_left (small x hx i (g13 i hi))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      refine orL_lt (n := 13) (f := fun i => 2^((k x >>> (4*i)) &&& 15)) r ?_
      intro i hi
      exact small x hx i (hR r hr i hi)
  have mapL (f : Nat → Nat) (ys : List (Option (List Nat))) : andL o f (ys.map VF) = andL o (fun y => f (VF y)) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons, andL_cons, andL_cons, ih]
  have listV : child (fun i => hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15))) S (Nat.mul o 8191) o ::
      R.map (fun r => orL (fun i => hot o (Nat.land (Nat.shiftRight K (Nat.mul 4 i)) (Nat.mul o 15))) r) = Y.map VF := by
    simp only [Y, List.map_cons, List.map_map]
    rfl
  have T13 (t : Nat) (x : E) : (c x >>> (13*t)) &&& 8191 < 2^13 := Nat.lt_of_le_of_lt (Tl t x) (by decide)
  intro x hx
  refine ⟨all x hx, sum x hx, ?_, ?_, ?_⟩
  · have e := first x hx
    have := top e
    rw [Nat.mul_zero, Nat.shiftRight_zero] at this
    omega
  · intro t ht
    have lt : t < n := mem t (List.mem_of_mem_tail ht)
    have q := Nat.eq_of_beq_eq_true (h4 t ht)
    have d := ((((T t lt).add hm (by intro x _; have := Tl t x; omega)).sub (T (t-1) (by omega)) (by
      intro x _; have := Tl (t-1) x; omega)).field 13 1 (by decide) (by decide) ho).eq ho q x hx
    have := top d
    have := Tl (t-1) x
    have := Tl t x
    omega
  · intro t ht
    have lt := mem t ht
    have q := Nat.eq_of_beq_eq_true (h5 t ht)
    rw [listV, mapL] at q
    have z := (andL_is ho Y (f := fun y x => ne 1 8191 ((c x >>> (13*t)) &&& 8191) (IF y x)) fun y hy =>
      ne_is ho hm (T t lt) (hV y hy) (fun x _ => T13 t x) (bV y hy)).eq (zero_is l) q x hx
    obtain ⟨y, hy, e⟩ := andL_zero _ Y (fun y _ => ne_le _ _) z
    have w := (ne_zero (T13 t x) (bV y hy x hx)).mp e
    rw [w]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
end
end EFLTable.Lanes

/-! Deel 4: van `Good` naar de oude schakelcontrole, en de ouder als geheel. -/
namespace EFLTable.Lanes

theorem insert_perm (a : Nat) (l : List Nat) : (insertSorted a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    rw [insertSorted]; split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b l)
theorem insert_sorted (a : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) : (insertSorted a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    have h' := List.pairwise_cons.mp h
    rw [insertSorted]; split
    · rename_i ab
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ab
      · exact Nat.le_trans ab (h'.1 x hx)
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h'.2⟩
      rcases List.mem_cons.mp ((insert_perm a l).mem_iff.mp hx) with rfl | hx
      · omega
      · exact h'.1 x hx
theorem sortL_perm (l : List Nat) : (sortL l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (insert_perm a (sortL l)).trans (ih.cons a)
theorem sortL_sorted (l : List Nat) : (sortL l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih => exact insert_sorted a (sortL l) ih

/-- Een oplopende lijst van positieve maskers wordt precies teruggelezen uit haar som. -/
theorem unpack_sum (v : Nat → Nat) (hv : ∀ s, v s ≤ 8191) (n f a : Nat) (hf : n ≤ f) (pos : ∀ s, a ≤ s → s < a+n → 1 ≤ v s) :
    unpack f (addL (fun s => v s * 2^(13*(s-a))) (List.range' a n)) = (List.range' a n).map v := by
  induction n generalizing f a with
  | zero =>
    change unpack f 0 = []
    cases f <;> simp [unpack]
  | succ n ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g+1 := ⟨f-1, by omega⟩
    have shift : addL (fun s => v s * 2^(13*(s-a))) (List.range' (a+1) n) =
        8192 * addL (fun s => v s * 2^(13*(s-(a+1)))) (List.range' (a+1) n) := by
      have gen : ∀ ys : List Nat, (∀ y ∈ ys, a+1 ≤ y) → addL (fun s => v s * 2^(13*(s-a))) ys =
          8192 * addL (fun s => v s * 2^(13*(s-(a+1)))) ys := by
        intro ys
        induction ys with
        | nil => intro _; rfl
        | cons y ys jh =>
          intro h
          change v y * 2^(13*(y-a)) + addL _ ys = 8192 * (v y * 2^(13*(y-(a+1))) + addL _ ys)
          have := h y (by simp)
          rw [jh fun z hz => h z (by simp [hz]), show 13*(y-a) = 13 + 13*(y-(a+1)) by omega, Nat.pow_add]
          ring
      exact gen _ fun y hy => by simp at hy; omega
    have e : addL (fun s => v s * 2^(13*(s-a))) (List.range' a (n+1)) =
        v a + 8192 * addL (fun s => v s * 2^(13*(s-(a+1)))) (List.range' (a+1) n) := by
      rw [← shift]
      change v a * 2^(13*(a-a)) + addL (fun s => v s * 2^(13*(s-a))) (List.range' (a+1) n) = _
      rw [Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    have p := pos a (le_refl _) (by omega)
    have b := hv a
    rw [e, unpack, ite_eq_right (by omega), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add,
      ih f (a+1) (by omega) (fun s hs ht => pos s (by omega) (by omega))]
    rfl

theorem rising (v : Nat → Nat) (n : Nat) (up : ∀ s, 1 ≤ s → s < n → v (s-1) < v s) :
    ((List.range' 0 n).map v).Pairwise (· < ·) := by
  have mono : ∀ j, j < n → ∀ i, i < j → v i < v j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj i hi
      have a := up (j+1) (by omega) hj
      rw [Nat.add_sub_cancel] at a
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Nat.lt_trans (ih (by omega) i h) a
      · exact a
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp at hi hj ⊢
  exact mono j hj i hij

/-- Doelcode en beelden: gelijk als gesorteerde lijsten. -/
theorem sorted_eq (c n : Nat) (hn : n ≤ 16) (I : List Nat) (len : I.length = n)
    (sum : addL (fun s => ((c >>> (13*s)) &&& 8191) * 2^(13*s)) (List.range' 0 n) = c)
    (first : 1 ≤ c &&& 8191)
    (up : ∀ s ∈ (List.range' 0 n).tail, (c >>> (13*(s-1))) &&& 8191 < (c >>> (13*s)) &&& 8191)
    (hit : ∀ s ∈ List.range' 0 n, (c >>> (13*s)) &&& 8191 ∈ I) : unpack 16 c = sortL I := by
  let v : Nat → Nat := fun s => (c >>> (13*s)) &&& 8191
  have hv : ∀ s, v s ≤ 8191 := fun _ => Nat.and_le_right
  have up' : ∀ s, 1 ≤ s → s < n → v (s-1) < v s := fun s a b => up s (by
    rw [List.tail_range']; simp; omega)
  have pos : ∀ s, s < n → 1 ≤ v s := by
    intro s
    cases s with
    | zero => intro _; simpa [v] using first
    | succ s => intro h; have := up' (s+1) (by omega) h; omega
  have un : unpack 16 c = (List.range' 0 n).map v := by
    have := unpack_sum v hv n 16 0 hn (fun s _ h => pos s (by omega))
    simp only [Nat.sub_zero] at this
    rw [← this]
    exact congrArg (unpack 16) sum.symm
  have inc := rising v n up'
  have nd : ((List.range' 0 n).map v).Nodup := inc.imp (fun h => Nat.ne_of_lt h)
  have sub : (List.range' 0 n).map v ⊆ I := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact hit s hs
  have perm : ((List.range' 0 n).map v).Perm I :=
    (nd.subperm sub).perm_of_length_le (by simp [len])
  rw [un]
  exact (perm.trans (sortL_perm I).symm).eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (inc.imp Nat.le_of_lt) (sortL_sorted I)
end EFLTable.Lanes

/-! Deel 5: de ouder als geheel en de eindstelling. -/
namespace EFLTable.Lanes

theorem bit_orL {Y : Type} (f : Y → Nat) (ys : List Y) (j : Nat) :
    (orL f ys).testBit j = true ↔ ∃ y ∈ ys, (f y).testBit j = true := by
  induction ys with
  | nil => simp [show orL f [] = 0 from rfl]
  | cons y ys ih =>
    change (f y ||| orL f ys).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp

theorem bit_img (sig m j : Nat) : ∀ n, (imgAux sig m n).testBit j = true ↔ ∃ i, i < n ∧ m.testBit i = true ∧ digit sig i = j := by
  intro n
  induction n with
  | zero => simp [imgAux]
  | succ n ih =>
    rw [imgAux, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, a, b, c⟩ | h)
      · exact ⟨i, by omega, b, c⟩
      · by_cases t : m.testBit n = true
        · rw [ite_eq_left t, Nat.testBit_two_pow] at h
          exact ⟨n, by omega, t, by simpa using h⟩
        · rw [ite_eq_right t] at h; simp at h
    · rintro ⟨i, a, b, c⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
      · exact Or.inl ⟨i, h, b, c⟩
      · right; rw [ite_eq_left b, Nat.testBit_two_pow]; simpa using c

theorem bit_pos (sig j : Nat) (xs : List Nat) :
    (imagePositions sig xs).testBit j = true ↔ ∃ i ∈ xs, digit sig i = j := by
  induction xs with
  | nil => simp [imagePositions]
  | cons i xs ih =>
    rw [imagePositions, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]; simp

theorem mem13 (i : Nat) : i ∈ i13 ↔ i < 13 := by simp only [i13, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem link_of_good {next : Tab} {slots : List (List Nat)} {S k : Nat} (hs : ∀ r ∈ slots, ∀ i ∈ r, i < 13)
    (n : Nat) (hn : n = slots.length + 1) (h16 : n ≤ 16)
    (g : Good (List.range' 0 n) slots S (k % 2^52) (next.get (k / 2^52))) : fastLink next slots S k = true := by
  obtain ⟨all, sum, first, up, hit⟩ := g
  let sig := k % 2^52
  have nib (i : Nat) : (sig >>> (4*i)) &&& 15 = (sig >>> (4*i)) % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  have small (i : Nat) (hi : i < 13) : (sig >>> (4*i)) &&& 15 < 13 := by
    by_contra no
    have b : (orL (fun i => 2^((sig >>> (4*i)) &&& 15)) i13).testBit ((sig >>> (4*i)) &&& 15) = true :=
      (bit_orL _ _ _).mpr ⟨i, (mem13 i).mpr hi, by simp [Nat.testBit_two_pow_self]⟩
    rw [all] at b
    have : (8191 : Nat).testBit ((sig >>> (4*i)) &&& 15) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 8191 < 2^13) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this] at b
  have dig (i : Nat) (hi : i < 13) : digit sig i = (sig >>> (4*i)) &&& 15 := by
    have := small i hi
    rw [nib] at this ⊢
    exact Nat.mod_eq_of_lt this
  have full : img sig 8191 = 8191 := by
    rw [← all]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Bool.eq_iff_iff, img, bit_img, bit_orL]
    constructor
    · rintro ⟨i, hi, _, e⟩
      exact ⟨i, (mem13 i).mpr hi, by rw [Nat.testBit_two_pow, ← dig i hi]; simpa using e⟩
    · rintro ⟨i, hi, e⟩
      have hi := (mem13 i).mp hi
      refine ⟨i, hi, ?_, ?_⟩
      · have : (2^13-1 : Nat).testBit i = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hi
        rw [all]; exact this
      · rw [Nat.testBit_two_pow, ← dig i hi] at e; simpa using e
  have im : orL (fun i => 2^((sig >>> (4*i)) &&& 15) &&& ((S >>> i) &&& 1) * 8191) i13 = img sig S := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Bool.eq_iff_iff, img, bit_img, bit_orL]
    have key (i : Nat) (hi : i < 13) : (2^((sig >>> (4*i)) &&& 15) &&& ((S >>> i) &&& 1) * 8191).testBit j = true ↔
        S.testBit i = true ∧ digit sig i = j := by
      rw [Nat.testBit_and, Nat.testBit_two_pow, dig i hi]
      have s := small i hi
      have b : S.testBit i = decide ((S >>> i) &&& 1 = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.and_le_right : (S >>> i) &&& 1 ≤ 1) with z | z
      · simp [b, z]
      · rw [b, z, show 1 * 8191 = 2^13-1 from rfl, Nat.testBit_two_pow_sub_one]
        simp; intro h; omega
    constructor
    · rintro ⟨i, hi, e⟩
      have hi := (mem13 i).mp hi
      exact ⟨i, hi, (key i hi).mp e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, (mem13 i).mpr hi, (key i hi).mpr e⟩
  have ip (r : List Nat) (hr : ∀ i ∈ r, i < 13) : orL (fun i => 2^((sig >>> (4*i)) &&& 15)) r = imagePositions sig r := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Bool.eq_iff_iff, bit_pos, bit_orL]
    constructor
    · rintro ⟨i, hi, e⟩
      rw [Nat.testBit_two_pow, ← dig i (hr i hi)] at e
      exact ⟨i, hi, by simpa using e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, by rw [Nat.testBit_two_pow, ← dig i (hr i hi)]; simpa using e⟩
  have lst : orL (fun i => 2^((sig >>> (4*i)) &&& 15) &&& ((S >>> i) &&& 1) * 8191) i13 ::
      slots.map (fun r => orL (fun i => 2^((sig >>> (4*i)) &&& 15)) r) = img sig S :: slots.map (imagePositions sig) := by
    rw [im, List.map_congr_left fun r hr => ip r (hs r hr)]
  have fin := sorted_eq (next.get (k / 2^52)) n h16 (img sig S :: slots.map (imagePositions sig)) (by simp [hn]) sum first up
    (by rw [← lst]; exact hit)
  simp only [fastLink, Bool.and_eq_true, beq_iff_eq]
  exact ⟨full, fin⟩

/-- paren van nieuwe lijnen en schakels; faalt bij ongelijke lengte -/
noncomputable def zip2 : List Nat → List Nat → Option (List E) := fun a =>
  List.rec (fun b => List.rec (some []) (fun _ _ _ => none) b)
    (fun x _ r b => List.rec none (fun y t _ => Option.rec none (fun l => some ((x,y) :: l)) (r t)) b) a

theorem zip2_ok {f : Nat → Nat → Bool} : ∀ {a b : List Nat} {l : List E}, zip2 a b = some l →
    (∀ x ∈ l, f x.1 x.2 = true) → zipOK f a b = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | x :: a, y :: b, l, h, p => by
    change (Option.rec none (fun l => some ((x,y) :: l)) (zip2 a b) : Option (List E)) = some l at h
    cases e : zip2 a b with
    | none => rw [e] at h; cases h
    | some t =>
      rw [e] at h
      obtain rfl : (x,y) :: t = l := Option.some.inj h
      simp only [zipOK, Bool.and_eq_true]
      exact ⟨p (x,y) (by simp), zip2_ok e fun z hz => p z (by simp [hz])⟩

noncomputable def laneParent (next : Tab) (len code : Nat) (links : List Nat) : Bool :=
  let rep := unpack 16 code
  let R := rep.map positions
  Option.rec false (fun l =>
    let c := fun x : E => get next (Nat.shiftRight x.2 52)
    Bool.rec false (Bool.rec false
      (test (pk (fun _ => 1) l) (pk (fun x => Nat.land x.2 4503599627370495) l) (pk (fun x => Nat.land x.1 8191) l)
        (pk c l) (List.range' 0 (Nat.succ rep.length)) R)
      (allL (fun x => Nat.ble (c x) 26959946667150639794667015087019630673637144422540572481103610249215) l))
      (Nat.ble rep.length 15)) (zip2 (go (masks rep) 13 len 8191 0 []) links)

theorem orL_congr {Y : Type} {f g : Y → Nat} (ys : List Y) (h : ∀ y ∈ ys, f y = g y) : orL f ys = orL g ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change Nat.lor (f y) (orL f ys) = Nat.lor (g y) (orL g ys)
    rw [h y (by simp), ih fun z hz => h z (by simp [hz])]

theorem laneParent_sound (next : Tab) (len code : Nat) (links : List Nat)
    (h : laneParent next len code links = true) : fastParent next len code links = true := by
  simp only [laneParent, go_gen] at h
  cases e : zip2 (gen (unpack 16 code) 13 len 8191) links with
  | none => rw [e] at h; cases h
  | some l =>
    rw [e] at h
    obtain ⟨sz, h⟩ := and3 h
    obtain ⟨bd, t⟩ := and3 h
    rw [allL_iff] at bd
    have sz := Nat.le_of_ble_eq_true sz
    have hR : ∀ r ∈ (unpack 16 code).map positions, ∀ i ∈ r, i < 13 := by
      intro r hr i hi
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
      simp [positions] at hi; exact hi.1
    have hc : ∀ x ∈ l, get next (Nat.shiftRight x.2 52) < 2^224 := fun x hx =>
      Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true (bd x hx)) (by decide)
    have good := test_good ((unpack 16 code).length+1) (by omega) ((unpack 16 code).map positions) hR
      (Is.of _ fun _ _ => by decide) (fun x => Nat.land x.2 4503599627370495)
      (Is.of _ fun x _ => Nat.lt_of_le_of_lt (Nat.and_le_right : x.2 &&& 4503599627370495 ≤ _) (by decide))
      (Is.of _ fun x _ => Nat.lt_of_le_of_lt (Nat.and_le_right : x.1 &&& 8191 ≤ _) (by decide))
      (Is.of _ hc) t (by omega)
    refine zip2_ok e fun x hx => ?_
    have g := good x hx
    have k52 : Nat.land x.2 4503599627370495 = x.2 % 2^52 := Nat.and_two_pow_sub_one_eq_mod _ 52
    have cc : get next (Nat.shiftRight x.2 52) = next.get (x.2 / 2^52) := by
      rw [get_eq]; exact congrArg next.get (Nat.shiftRight_eq_div_pow _ _)
    rw [k52, cc] at g
    have s13 (S : Nat) (i : Nat) (hi : i < 13) : ((S &&& 8191) >>> i) &&& 1 = (S >>> i) &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and,
        show (8191:Nat) = 2^13-1 from rfl, Nat.testBit_two_pow_sub_one]
      cases j with
      | zero => simp [hi]
      | succ j => simp [Nat.testBit_succ]
    have same := orL_congr (f := fun i => 2^(((x.2 % 2^52) >>> (4*i)) &&& 15) &&& ((Nat.land x.1 8191 >>> i) &&& 1) * 8191)
      (g := fun i => 2^(((x.2 % 2^52) >>> (4*i)) &&& 15) &&& ((x.1 >>> i) &&& 1) * 8191) i13 (by
        intro i hi
        have e : (Nat.land x.1 8191 >>> i) &&& 1 = (x.1 >>> i) &&& 1 := s13 x.1 i ((mem13 i).mp hi)
        simp only [e])
    refine link_of_good hR ((unpack 16 code).length+1) (by simp) (by omega) ⟨g.all, g.sum, g.first, g.up, ?_⟩
    rw [← same]
    exact g.hit

theorem all_mono {f g : Nat → List Nat → Bool} (h : ∀ c d, f c d = true → g c d = true) :
    ∀ t : Tab, t.all f = true → t.all g = true
  | .leaf c d, a => h c d a
  | .node l r, a => by
    simp only [Tab.all, Bool.and_eq_true] at a ⊢
    exact ⟨all_mono h l a.1, all_mono h r a.2⟩

/-- Eindstelling: wie de nieuwe controle doorstaat, doorstaat de oude. -/
theorem lanes {D next : Tab} {len : Nat} (h : D.all (laneParent next len) = true) : D.all (fastParent next len) = true :=
  all_mono (laneParent_sound next len) D h
end EFLTable.Lanes

