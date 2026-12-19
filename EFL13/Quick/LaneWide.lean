module
public import EFL13.Quick.PopCount
public import Mathlib.Tactic.Ring
/-!
# Stroken van willekeurige breedte `w`

`pk w f l` zet de waarden `f x` voor `x` in `l` naast elkaar in een getal, elk in `w` bits.
-/
@[expose] public section
namespace EFLQuick.Wide
section
variable {X : Type}

noncomputable def pk (w : Nat) (f : X → Nat) (l : List X) : Nat :=
  List.rec 0 (fun x _ r => Nat.add (f x) (Nat.shiftLeft r w)) l
theorem pk_cons (w : Nat) (f : X → Nat) (x : X) (l : List X) : pk w f (x :: l) = 2^w * pk w f l + f x := by
  change f x + (pk w f l <<< w) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
theorem low {w a : Nat} (A : Nat) (ha : a < 2^w) (j : Nat) :
    (2^w * A + a).testBit j = if j < w then a.testBit j else A.testBit (j - w) := Nat.testBit_two_pow_mul_add A ha j

/-- `v` stelt `f` voor op `l` in stroken van `w` bits -/
def Is (w : Nat) (l : List X) (v : Nat) (f : X → Nat) : Prop := v = pk w f l ∧ ∀ x ∈ l, f x < 2^w
variable {w : Nat} {l : List X}

theorem pk_inj {f g : X → Nat} {l : List X} (hf : ∀ x ∈ l, f x < 2^w) (hg : ∀ x ∈ l, g x < 2^w)
    (h : pk w f l = pk w g l) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [pk_cons, pk_cons] at h
    have a := hf x (by simp)
    have b := hg x (by simp)
    have e : f x = g x := by
      have t : (2^w * pk w f l + f x) % 2^w = (2^w * pk w g l + g x) % 2^w := by rw [h]
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at t
    have t : pk w f l = pk w g l := by
      rw [e] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) (Nat.add_right_cancel h)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact e
    · exact ih (fun z hz => hf z (by simp [hz])) (fun z hz => hg z (by simp [hz])) t y hy

theorem Is.eq {v u : Nat} {f g : X → Nat} (a : Is w l v f) (b : Is w l u g) (h : v = u) : ∀ x ∈ l, f x = g x := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := b
  exact pk_inj hf hg h

theorem Is.add {v u : Nat} {f g : X → Nat} (a : Is w l v f) (b : Is w l u g)
    (h : ∀ x ∈ l, f x + g x < 2^w) : Is w l (Nat.add v u) (fun x => f x + g x) := by
  obtain ⟨rfl, _⟩ := a
  obtain ⟨rfl, _⟩ := b
  refine ⟨?_, h⟩
  change pk w f l + pk w g l = _
  clear h
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih (fun y hy => by simp_all) (fun y hy => by simp_all)]; ring

theorem Is.mul {v : Nat} {f : X → Nat} (c : Nat) (a : Is w l v f)
    (h : ∀ x ∈ l, f x * c < 2^w) : Is w l (Nat.mul v c) (fun x => f x * c) := by
  obtain ⟨rfl, _⟩ := a
  refine ⟨?_, h⟩
  change pk w f l * c = _
  clear h
  induction l with
  | nil => simp [pk]
  | cons x l ih => rw [pk_cons, pk_cons, ← ih (fun y hy => by simp_all)]; ring

theorem pk_le {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, g x ≤ f x) : pk w g l ≤ pk w f l := by
  induction l with
  | nil => exact le_refl _
  | cons x l ih =>
    rw [pk_cons, pk_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih fun y hy => h y (by simp [hy]))) (h x (by simp))

theorem Is.sub {v u : Nat} {f g : X → Nat} (a : Is w l v f) (b : Is w l u g)
    (h : ∀ x ∈ l, g x ≤ f x) : Is w l (Nat.sub v u) (fun x => f x - g x) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, _⟩ := b
  refine ⟨?_, fun x hx => Nat.lt_of_le_of_lt (Nat.sub_le ..) (hf x hx)⟩
  change pk w f l - pk w g l = _
  induction l with
  | nil => rfl
  | cons x l ih =>
    have a := h x (by simp)
    have t : ∀ y ∈ l, g y ≤ f y := fun y hy => h y (by simp [hy])
    have b := pk_le (w := w) t
    rw [pk_cons, pk_cons, pk_cons, ← ih t (fun y hy => hf y (by simp [hy])) (fun y hy => by simp_all), Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^w) b
    omega

theorem bitop (op : Nat → Nat → Nat) (b : Bool → Bool → Bool)
    (hop : ∀ x y j, (op x y).testBit j = b (x.testBit j) (y.testBit j)) (h0 : op 0 0 = 0)
    (hlt : ∀ x y, x < 2^w → y < 2^w → op x y < 2^w) {v u : Nat} {f g : X → Nat}
    (a : Is w l v f) (c : Is w l u g) : Is w l (op v u) (fun x => op (f x) (g x)) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, hg⟩ := c
  refine ⟨?_, fun x hx => hlt _ _ (hf x hx) (hg x hx)⟩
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

theorem Is.land {v u : Nat} {f g : X → Nat} (a : Is w l v f) (b : Is w l u g) : Is w l (Nat.land v u) (fun x => f x &&& g x) :=
  bitop (fun x y => x &&& y) (· && ·) (fun _ _ _ => Nat.testBit_and ..) rfl (fun _ _ a _ => Nat.lt_of_le_of_lt Nat.and_le_left a) a b
theorem Is.lor {v u : Nat} {f g : X → Nat} (a : Is w l v f) (b : Is w l u g) : Is w l (Nat.lor v u) (fun x => f x ||| g x) :=
  bitop (fun x y => x ||| y) (· || ·) (fun _ _ _ => Nat.testBit_or ..) rfl (fun _ _ a b => Nat.or_lt_two_pow a b) a b
theorem Is.xor {v u : Nat} {f g : X → Nat} (a : Is w l v f) (b : Is w l u g) : Is w l (Nat.xor v u) (fun x => f x ^^^ g x) :=
  bitop (fun x y => x ^^^ y) (· ^^ ·) (fun _ _ _ => Nat.testBit_xor ..) rfl (fun _ _ a b => Nat.xor_lt_two_pow a b) a b

/-- een veld binnen elke strook uitlezen -/
theorem Is.field {v m : Nat} {f : X → Nat} (s c : Nat) (hs : s ≤ w) (hc : c < 2^(w-s))
    (a : Is w l v f) (hm : Is w l m (fun _ => c)) : Is w l (Nat.land (Nat.shiftRight v s) m) (fun x => (f x >>> s) &&& c) := by
  obtain ⟨rfl, hf⟩ := a
  obtain ⟨rfl, _⟩ := hm
  have c' : c < 2^w := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_, fun x _ => Nat.lt_of_le_of_lt Nat.and_le_right c'⟩
  change (pk w f l >>> s) &&& _ = _
  induction l with
  | nil => simp [pk]
  | cons x l ih =>
    rw [pk_cons, pk_cons, pk_cons, ← ih (fun y hy => hf y (by simp [hy])) (fun _ _ => c')]
    apply Nat.eq_of_testBit_eq
    intro j
    have a := hf x (by simp)
    have r : (f x >>> s) &&& c < 2^w := Nat.lt_of_le_of_lt Nat.and_le_right c'
    rw [Nat.testBit_and, Nat.testBit_shiftRight, low _ a, low _ c', low _ r]
    by_cases h : j < w
    · simp only [h, ite_true, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases h2 : s + j < w
      · simp [h2]
      · have : c.testBit j = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · simp only [h, ite_false, show ¬ s + j < w by omega, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [show s + j - w = s + (j - w) by omega]
theorem Is.const {o : Nat} (ho : Is w l o (fun _ => 1)) (c : Nat) (hc : c < 2^w) : Is w l (Nat.mul o c) (fun _ => c) := by
  have := ho.mul c (by intro _ _; omega)
  simpa using this
end

/-- een gewoon getal, gelezen als rij velden van `w` bits -/
theorem fields {w : Nat} (c : Nat) (hc : c < 2^w) (R : Nat) : ∀ n a,
    Nat.land (Nat.shiftRight R (w*a)) (pk w (fun _ => c) (List.range' a n)) = pk w (fun k => (R >>> (w*k)) &&& c) (List.range' a n) := by
  intro n
  induction n with
  | zero => intro a; exact Nat.and_zero _
  | succ n ih =>
    intro a
    rw [List.range'_succ, pk_cons, pk_cons, ← ih (a+1)]
    change (R >>> (w*a)) &&& _ = _
    apply Nat.eq_of_testBit_eq
    intro j
    have t : (R >>> (w*a)) &&& c < 2^w := Nat.lt_of_le_of_lt Nat.and_le_right hc
    rw [Nat.testBit_and, low _ hc, low _ t]
    split
    · rw [Nat.testBit_and]
    · change _ = ((R >>> (w*(a+1))) &&& _).testBit _
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.mul_succ]
      congr 2; omega

theorem fields_is {w : Nat} (c : Nat) (hc : c < 2^w) (R n : Nat) {u : Nat} (hu : Is w (List.range' 0 n) u (fun _ => c)) :
    Is w (List.range' 0 n) (Nat.land R u) (fun k => (R >>> (w*k)) &&& c) := by
  obtain ⟨rfl, _⟩ := hu
  exact ⟨fields c hc R n 0, fun k _ => Nat.lt_of_le_of_lt Nat.and_le_right hc⟩
end EFLQuick.Wide
