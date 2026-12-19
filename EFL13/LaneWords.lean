module
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Bitwise
/-!
# Stroken

Een lijst getallen staat als één getal, met een strook van `W` bits per element. Elke bewerking
op dat getal werkt op alle elementen tegelijk.
-/
@[expose] public section
/-! Deel 1: stroken van W bits. Een lijst waarden staat als één getal `pk W f l`. -/
namespace EFLLanes
variable {X : Type} {W : Nat}

noncomputable def pk (W : Nat) (f : X → Nat) (l : List X) : Nat :=
  List.rec 0 (fun x _ r => Nat.add (f x) (Nat.shiftLeft r W)) l

theorem pk_nil (f : X → Nat) : pk W f [] = 0 := rfl
theorem pk_cons (f : X → Nat) (x : X) (l : List X) : pk W f (x :: l) = 2^W * pk W f l + f x := by
  change f x + (pk W f l <<< W) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem low {a : Nat} (A : Nat) (ha : a < 2^W) (j : Nat) :
    (2^W * A + a).testBit j = if j < W then a.testBit j else A.testBit (j - W) :=
  Nat.testBit_two_pow_mul_add A ha j

theorem pk_congr {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, f x = g x) : pk W f l = pk W g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pk_cons, pk_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem pk_inj {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W)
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

theorem pk_add (f g : X → Nat) (l : List X) : Nat.add (pk W f l) (pk W g l) = pk W (fun x => f x + g x) l := by
  change pk W f l + pk W g l = _
  induction l with
  | nil => rfl
  | cons x l ih => rw [pk_cons, pk_cons, pk_cons, ← ih]; ring

theorem pk_mul (f : X → Nat) (c : Nat) (l : List X) : Nat.mul (pk W f l) c = pk W (fun x => f x * c) l := by
  change pk W f l * c = _
  induction l with
  | nil => simp [pk_nil]
  | cons x l ih => rw [pk_cons, pk_cons, ← ih]; ring

theorem pk_shl (f : X → Nat) (c : Nat) (l : List X) :
    Nat.shiftLeft (pk W f l) c = pk W (fun x => f x * 2^c) l := by
  change pk W f l <<< c = _
  rw [Nat.shiftLeft_eq]
  exact pk_mul f (2^c) l

theorem pk_le {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, g x ≤ f x) : pk W g l ≤ pk W f l := by
  induction l with
  | nil => exact le_refl _
  | cons x l ih =>
    rw [pk_cons, pk_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih fun y hy => h y (by simp [hy]))) (h x (by simp))

theorem pk_sub {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, g x ≤ f x) :
    Nat.sub (pk W f l) (pk W g l) = pk W (fun x => f x - g x) l := by
  change pk W f l - pk W g l = _
  induction l with
  | nil => rfl
  | cons x l ih =>
    have a := h x (by simp)
    have t : ∀ y ∈ l, g y ≤ f y := fun y hy => h y (by simp [hy])
    have b := pk_le (W := W) t
    rw [pk_cons, pk_cons, pk_cons, ← ih t, Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^W) b
    omega

theorem pk_bit (op : Nat → Nat → Nat) (b : Bool → Bool → Bool)
    (hop : ∀ x y j, (op x y).testBit j = b (x.testBit j) (y.testBit j)) (h0 : op 0 0 = 0)
    (hlt : ∀ x y, x < 2^W → y < 2^W → op x y < 2^W)
    {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W) :
    op (pk W f l) (pk W g l) = pk W (fun x => op (f x) (g x)) l := by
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

theorem pk_land {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W) :
    Nat.land (pk W f l) (pk W g l) = pk W (fun x => f x &&& g x) l :=
  pk_bit (fun x y => x &&& y) (· && ·) (fun _ _ _ => Nat.testBit_and ..) rfl
    (fun _ _ a _ => Nat.lt_of_le_of_lt Nat.and_le_left a) hf hg

theorem pk_lor {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W) :
    Nat.lor (pk W f l) (pk W g l) = pk W (fun x => f x ||| g x) l :=
  pk_bit (fun x y => x ||| y) (· || ·) (fun _ _ _ => Nat.testBit_or ..) rfl
    (fun _ _ a b => Nat.or_lt_two_pow a b) hf hg

theorem pk_xor {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^W) (hg : ∀ x ∈ l, g x < 2^W) :
    Nat.xor (pk W f l) (pk W g l) = pk W (fun x => f x ^^^ g x) l :=
  pk_bit (fun x y => x ^^^ y) (· ^^ ·) (fun _ _ _ => Nat.testBit_xor ..) rfl
    (fun _ _ a b => Nat.xor_lt_two_pow a b) hf hg

/-- Een veld uitlezen: schuiven en maskeren, in alle stroken tegelijk. -/
theorem pk_field {f : X → Nat} {l : List X} (s c : Nat) (hs : s ≤ W) (hc : c < 2^(W - s))
    (hf : ∀ x ∈ l, f x < 2^W) :
    Nat.land (Nat.shiftRight (pk W f l) s) (pk W (fun _ => c) l) = pk W (fun x => (f x >>> s) &&& c) l := by
  change (pk W f l >>> s) &&& _ = _
  have c' : c < 2^W := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  induction l with
  | nil => simp [pk_nil]
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih fun y hy => hf y (by simp [hy])]
    apply Nat.eq_of_testBit_eq
    intro j
    have a := hf x (by simp)
    have r : (f x >>> s) &&& c < 2^W := Nat.lt_of_le_of_lt Nat.and_le_right c'
    rw [Nat.testBit_and, Nat.testBit_shiftRight, low _ a, low _ c', low _ r]
    by_cases h : j < W
    · simp only [h, ite_true, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases h2 : s + j < W
      · simp [h2]
      · have : c.testBit j = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · simp only [h, ite_false, show ¬ s + j < W by omega, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [show s + j - W = s + (j - W) by omega]
/-! Deel 2: de controle op hele stroken, en wat die per schakel betekent. -/

/-- `v` stelt de functie `f` voor op de lijst `l`, met waarden onder `2^W`. -/
def Is (W : Nat) (l : List X) (v : Nat) (f : X → Nat) : Prop := v = pk W f l ∧ ∀ x ∈ l, f x < 2^W

theorem Is.of {l : List X} (f : X → Nat) (h : ∀ x ∈ l, f x < 2^W) : Is W l (pk W f l) f := ⟨rfl, h⟩

theorem Is.eq {l : List X} {v w : Nat} {f g : X → Nat} (a : Is W l v f) (b : Is W l w g) (h : v = w) :
    ∀ x ∈ l, f x = g x := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact pk_inj hf hg h

theorem Is.land {l : List X} {v w : Nat} {f g : X → Nat} (a : Is W l v f) (b : Is W l w g) :
    Is W l (Nat.land v w) (fun x => f x &&& g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_land hf hg, fun x hx => Nat.lt_of_le_of_lt Nat.and_le_left (hf x hx)⟩

theorem Is.lor {l : List X} {v w : Nat} {f g : X → Nat} (a : Is W l v f) (b : Is W l w g) :
    Is W l (Nat.lor v w) (fun x => f x ||| g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_lor hf hg, fun x hx => Nat.or_lt_two_pow (hf x hx) (hg x hx)⟩

theorem Is.xor {l : List X} {v w : Nat} {f g : X → Nat} (a : Is W l v f) (b : Is W l w g) :
    Is W l (Nat.xor v w) (fun x => f x ^^^ g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact ⟨pk_xor hf hg, fun x hx => Nat.xor_lt_two_pow (hf x hx) (hg x hx)⟩

theorem Is.add {l : List X} {v w : Nat} {f g : X → Nat} (a : Is W l v f) (b : Is W l w g)
    (h : ∀ x ∈ l, f x + g x < 2^W) : Is W l (Nat.add v w) (fun x => f x + g x) := by
  obtain ⟨rfl, _⟩ := a
  obtain ⟨rfl, _⟩ := b
  exact ⟨pk_add .., h⟩

theorem Is.sub {l : List X} {v w : Nat} {f g : X → Nat} (a : Is W l v f) (b : Is W l w g)
    (h : ∀ x ∈ l, g x ≤ f x) : Is W l (Nat.sub v w) (fun x => f x - g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, _⟩ := b
  exact ⟨pk_sub h, fun x hx => Nat.lt_of_le_of_lt (Nat.sub_le ..) (hf x hx)⟩

theorem Is.mul {l : List X} {v : Nat} {f : X → Nat} (c : Nat) (a : Is W l v f)
    (h : ∀ x ∈ l, f x * c < 2^W) : Is W l (Nat.mul v c) (fun x => f x * c) := by
  obtain ⟨rfl, _⟩ := a
  exact ⟨pk_mul .., h⟩

theorem Is.shl {l : List X} {v : Nat} {f : X → Nat} (c : Nat) (a : Is W l v f)
    (h : ∀ x ∈ l, f x * 2^c < 2^W) : Is W l (Nat.shiftLeft v c) (fun x => f x * 2^c) := by
  obtain ⟨rfl, _⟩ := a
  exact ⟨pk_shl .., h⟩

/-- `o` heeft een 1 in elke strook. -/
theorem Is.const {l : List X} {o : Nat} (ho : Is W l o (fun _ => 1)) (c : Nat) (hc : c < 2^W) :
    Is W l (Nat.mul o c) (fun _ => c) := by
  have := ho.mul c (by intro _ _; omega)
  simpa using this

theorem Is.field {l : List X} {v m : Nat} {f : X → Nat} (s c : Nat) (hs : s ≤ W) (hc : c < 2^(W-s))
    (a : Is W l v f) (hm : Is W l m (fun _ => c)) :
    Is W l (Nat.land (Nat.shiftRight v s) m) (fun x => (f x >>> s) &&& c) := by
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

theorem zero_is (l : List X) : Is W l 0 (fun _ => 0) := by
  refine ⟨?_, by simp⟩
  induction l with
  | nil => rfl
  | cons x l ih => rw [pk_cons, ← ih]; norm_num

theorem orL_is {Y : Type} {l : List X} {V : Y → Nat} {f : Y → X → Nat} (ys : List Y)
    (h : ∀ y ∈ ys, Is W l (V y) (f y)) : Is W l (orL V ys) (fun x => orL (fun y => f y x) ys) := by
  induction ys with
  | nil => exact zero_is l
  | cons y ys ih => exact (h y (by simp)).lor (ih fun z hz => h z (by simp [hz]))

theorem andL_is {Y : Type} {l : List X} {o : Nat} (ho : Is W l o (fun _ => 1)) {V : Y → Nat} {f : Y → X → Nat}
    (ys : List Y) (h : ∀ y ∈ ys, Is W l (V y) (f y)) : Is W l (andL o V ys) (fun x => andL 1 (fun y => f y x) ys) := by
  induction ys with
  | nil => exact ho
  | cons y ys ih => exact (h y (by simp)).land (ih fun z hz => h z (by simp [hz]))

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


/-! Eerst uitrekenen, dan doorgeven. -/
noncomputable def force {α : Sort _} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {α : Sort _} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-! Tabellen van paren: een lijst `l1 ×ˢ l2` in één getal. -/
variable {Y : Type}
theorem pk_append (f : X → Nat) (l l' : List X) : pk W f (l ++ l') = pk W f l + 2^(W * l.length) * pk W f l' := by
  induction l with
  | nil => simp [pk_nil]
  | cons x l ih =>
    rw [List.cons_append, pk_cons, pk_cons, ih, List.length_cons, show W * (l.length + 1) = W + W * l.length by ring, Nat.pow_add]; ring
theorem pk_map (f : Y → Nat) (g : X → Y) (l : List X) : pk W f (l.map g) = pk W (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, pk_cons, pk_cons, ih]
theorem pk_prod (f : X × Y → Nat) (a : List X) (b : List Y) :
    pk W f (a ×ˢ b) = pk (W * b.length) (fun x => pk W (fun y => f (x,y)) b) a := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.product_cons, pk_append, pk_map, List.length_map, ih, pk_cons]; ring
/-- dezelfde rij voor elke eerste ingang: één vermenigvuldiging -/
theorem Is.snd {a : List X} {b : List Y} {v o : Nat} {f : Y → Nat} (h : Is W b v f)
    (ho : o = pk (W * b.length) (fun _ => 1) a) : Is W (a ×ˢ b) (Nat.mul o v) (fun x => f x.2) := by
  obtain ⟨rfl, hf⟩ := h
  subst ho
  refine ⟨?_, fun x hx => hf _ (List.mem_product.mp hx).2⟩
  rw [pk_prod, pk_mul]
  exact pk_congr fun x _ => Nat.one_mul _
/-- dezelfde kolom voor elke tweede ingang -/
theorem Is.fst {a : List X} {b : List Y} {v o : Nat} {f : X → Nat} (h : v = pk (W * b.length) f a)
    (hf : ∀ x ∈ a, f x < 2^W) (ho : o = pk W (fun _ => 1) b) : Is W (a ×ˢ b) (Nat.mul v o) (fun x => f x.1) := by
  subst h; subst ho
  refine ⟨?_, fun x hx => hf _ (List.mem_product.mp hx).1⟩
  rw [pk_prod, pk_mul]
  exact pk_congr fun x _ => by
    have := pk_mul (W := W) (fun _ : Y => 1) (f x) b
    rw [Nat.mul_comm (f x)]; exact this.trans (pk_congr fun y _ => Nat.one_mul _)
/-- de tabel met overal 1 -/
theorem one_prod {a : List X} {b : List Y} (hW : 0 < W) : Is W (a ×ˢ b)
    (Nat.mul (pk (W * b.length) (fun _ => 1) a) (pk W (fun _ => 1) b)) (fun _ => 1) :=
  Is.fst (f := fun _ => 1) rfl (fun _ _ => Nat.one_lt_two_pow (by omega)) rfl

/-! Een rij opbouwen als boom: telkens twee helften samenvoegen. -/
noncomputable def build {α : Type} (W : Nat) (f : X → Nat) (d : Nat) : List X → (Nat → List X → α) → α :=
  Nat.rec (fun l k => List.rec (k 0 []) (fun x t _ => force (f x) fun v => k v t) l)
    (fun d r l k => r l fun a t => r t fun b u => force (Nat.add a (Nat.shiftLeft b (Nat.mul W (Nat.pow 2 d)))) fun v => k v u) d
theorem build_eq {α : Type} (f : X → Nat) : ∀ d (l : List X) (k : Nat → List X → α),
    build W f d l k = k (pk W f (l.take (2^d))) (l.drop (2^d)) := by
  intro d
  induction d with
  | zero =>
    intro l k
    cases l with
    | nil => rfl
    | cons x t =>
      change force (f x) (fun v => k v t) = _
      have : pk W f ((x :: t).take (2^0)) = f x := by
        rw [show (x :: t).take (2^0) = [x] from rfl, pk_cons, pk_nil, Nat.mul_zero, Nat.zero_add]
      rw [force_eq, this]; rfl
  | succ d ih =>
    intro l k
    change build W f d l (fun a t => build W f d t fun b u => force (Nat.add a (Nat.shiftLeft b (Nat.mul W (Nat.pow 2 d)))) fun v => k v u) = _
    rw [ih, ih, force_eq]
    have e : l.take (2^(d+1)) = l.take (2^d) ++ (l.drop (2^d)).take (2^d) := by
      rw [Nat.pow_succ, Nat.mul_two, List.take_add]
    have g : l.drop (2^(d+1)) = (l.drop (2^d)).drop (2^d) := by rw [List.drop_drop, Nat.pow_succ, Nat.mul_two]
    have v : Nat.add (pk W f (l.take (2^d))) (Nat.shiftLeft (pk W f ((l.drop (2^d)).take (2^d))) (Nat.mul W (Nat.pow 2 d))) =
        pk W f (l.take (2^(d+1))) := by
      change pk W f (l.take (2^d)) + (pk W f ((l.drop (2^d)).take (2^d)) <<< (W * 2^d)) = _
      rw [e, pk_append, Nat.shiftLeft_eq, Nat.mul_comm _ (2^(W*2^d))]
      by_cases h : 2^d ≤ l.length
      · rw [List.length_take, Nat.min_eq_left h]
      · rw [List.drop_eq_nil_of_le (by omega)]; simp [pk_nil]
    rw [v, g]
/-- de hele lijst -/
noncomputable def whole {α : Type} (W : Nat) (f : X → Nat) (d : Nat) (l : List X) (k : Nat → α) : α :=
  build W f d l fun v t => List.rec (k v) (fun _ _ _ => k (pk W f l)) t
theorem whole_eq {α : Type} (f : X → Nat) (d : Nat) (l : List X) (k : Nat → α) : whole W f d l k = k (pk W f l) := by
  rw [whole, build_eq]
  cases h : l.drop (2^d) with
  | nil =>
    have := List.take_append_drop (2^d) l
    rw [h, List.append_nil] at this
    change k _ = _; rw [this]
  | cons _ _ => rfl
end EFLLanes

