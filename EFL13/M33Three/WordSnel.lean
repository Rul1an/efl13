module
public import EFL13.M33Three.WordTable13
@[expose] public section
/-!
# Snelle controle van een blad

`WordCover.fast` vergelijkt in elke kleurklasse alle lijnen een voor een. Hier staan alle
lijnen van alle dertien klassen naast elkaar in stroken van 14 bits; een verschuiving over
`d` plaatsen vergelijkt dan in een keer alle paren op afstand `d`.
-/
namespace EFLSnel
open EFLPaintedLeaf EFLWordCover
noncomputable section

/-! ## Rekenregels voor stroken -/
def sm (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(14*n) * f n + sm f n

theorem sm_lt {f : Nat → Nat} : ∀ n, (∀ i, i < n → f i < 2^14) → sm f n < 2^(14*n)
  | 0, _ => by simp [sm]
  | n+1, h => by
    have a := sm_lt n fun i hi => h i (by omega)
    have b := h n (by omega)
    have c : 2^(14*n) * f n + 2^(14*n) ≤ 2^(14*n) * 2^14 := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ b
    rw [sm, show 14*(n+1) = 14*n+14 by omega, Nat.pow_add]
    omega

theorem sm_bit {f : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i < 2^14) (i j : Nat) (hi : i < n) (hj : j < 14) :
    (sm f n).testBit (14*i+j) = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sm, Nat.testBit_two_pow_mul_add _ (sm_lt n fun i hi => h i (by omega))]
    by_cases e : i = n
    · subst e
      rw [ite_eq_right (by omega), show 14*i+j-14*i = j by omega]
    · rw [ite_eq_left (by omega), ih (fun i hi => h i (by omega)) (by omega)]

theorem sm_add (f g : Nat → Nat) : ∀ n, sm f n + sm g n = sm (fun i => f i + g i) n
  | 0 => rfl
  | n+1 => by
    simp only [sm]
    rw [← sm_add f g n, Nat.mul_add]; omega

theorem eq_sm {X n : Nat} {f : Nat → Nat} (hX : X < 2^(14*n)) (hf : ∀ i, i < n → f i < 2^14)
    (h : ∀ i j, i < n → j < 14 → X.testBit (14*i+j) = (f i).testBit j) : X = sm f n := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 14*n
  · have a := h (t/14) (t%14) (by omega) (by omega)
    have b := sm_bit n hf (t/14) (t%14) (by omega) (by omega)
    rw [Nat.div_add_mod] at a b
    rw [a, b]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (sm_lt n hf) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## De controle -/
def laag : Nat := 0x7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff
def hoog : Nat := 0x80020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000800200080020008002000
theorem laag_eq : laag = sm (fun _ => 8191) 208 := by decide +kernel
theorem hoog_eq : hoog = sm (fun _ => 8192) 208 := by decide +kernel

/-- geen enkele strook van `X` bevat precies een punt -/
def heel (X : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add X laag) hoog) (Nat.land (Nat.add (Nat.land X (Nat.add X laag)) laag) hoog)

theorem top_bit (x : Nat) (h : x < 2^13) : (x + 8191).testBit 13 = decide (x ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : x = 0
  · subst e; decide
  · simp only [ne_eq, e, not_false_eq_true, decide_true, decide_eq_true_eq]
    omega

theorem heel_sound {X : Nat} {f : Nat → Nat} (hX : X = sm f 208) (hf : ∀ i, i < 208 → f i < 2^13)
    (h : heel X = true) (i : Nat) (hi : i < 208) : f i = 0 ∨ f i &&& (f i - 1) ≠ 0 := by
  have e := Nat.eq_of_beq_eq_true h
  have z : X + laag = sm (fun i => f i + 8191) 208 := by rw [hX, laag_eq, sm_add]
  have zb (i) (hi : i < 208) : f i + 8191 < 2^14 := by have := hf i hi; omega
  have yb (i) (hi : i < 208) : f i &&& (f i + 8191) < 2^13 := Nat.lt_of_le_of_lt Nat.and_le_left (hf i hi)
  have y : X &&& (X + laag) = sm (fun i => f i &&& (f i + 8191)) 208 := by
    apply eq_sm
    · refine Nat.lt_of_le_of_lt Nat.and_le_left ?_
      rw [hX]; exact sm_lt 208 fun i hi => by have := hf i hi; omega
    · intro i hi; have := yb i hi; omega
    · intro i j hi hj
      rw [Nat.testBit_and, z, hX, sm_bit 208 zb i j hi hj,
        sm_bit 208 (fun i hi => by have := hf i hi; omega) i j hi hj, Nat.testBit_and]
  have w : (X &&& (X + laag)) + laag = sm (fun i => (f i &&& (f i + 8191)) + 8191) 208 := by rw [y, laag_eq, sm_add]
  have t := congrArg (·.testBit (14*i+13)) e
  change ((X + laag) &&& hoog).testBit _ = (((X &&& (X + laag)) + laag) &&& hoog).testBit _ at t
  rw [Nat.testBit_and, Nat.testBit_and, w, z, hoog_eq, sm_bit 208 zb i 13 hi (by decide),
    sm_bit 208 (fun _ _ => by decide) i 13 hi (by decide),
    sm_bit 208 (fun i hi => by have := yb i hi; omega) i 13 hi (by decide),
    top_bit _ (hf i hi), top_bit _ (yb i hi)] at t
  by_cases n : f i = 0
  · exact Or.inl n
  · right
    have s : f i &&& (f i + 8191) ≠ 0 := by
      have k : (8192 : Nat).testBit 13 = true := by decide
      simpa [n, k] using t
    intro bad
    apply s
    have hb := hf i hi
    apply Nat.eq_of_testBit_eq
    intro j
    have bj := congrArg (·.testBit j) bad
    simp only [Nat.testBit_and, Nat.zero_testBit] at bj ⊢
    by_cases hj : j < 13
    · rw [show f i + 8191 = 2^13 * 1 + (f i - 1) by omega, Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_left hj]
      exact bj
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

def rij (g : List Nat) : Nat := List.rec 0 (fun a _ r => Nat.lor a (Nat.shiftLeft r 182)) g
def kol (gs : List (List Nat)) : Nat := List.rec 0 (fun g _ r => Nat.lor (rij g) (Nat.shiftLeft r 14)) gs
def schuif (t : Nat → Bool) (s P f : Nat) : Nat → Bool :=
  Nat.rec (fun _ => false) (fun _ r Q => Bool.rec (Bool.rec false (r (Nat.shiftRight Q s)) (t (Nat.land P Q))) true (Nat.beq Q 0)) f

def at0 (g : List Nat) (l : Nat) : Nat := g[l]?.getD 0

theorem at0_lt {g : List Nat} {n : Nat} (hg : ∀ a ∈ g, a < 2^n) (l : Nat) : at0 g l < 2^n := by
  unfold at0
  cases h : g[l]? with
  | none => exact Nat.two_pow_pos n
  | some a => exact hg a (List.mem_of_getElem? h)

theorem rij_bit (g : List Nat) (hg : ∀ a ∈ g, a < 2^13) : ∀ l j, j < 182 →
    (rij g).testBit (182*l+j) = (at0 g l).testBit j := by
  induction g with
  | nil => intro l j _; change (0:Nat).testBit _ = (0:Nat).testBit _; simp
  | cons a g ih =>
    intro l j hj
    change (a ||| (rij g <<< 182)).testBit _ = _
    have ha := hg a (by simp)
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases l with
    | zero => simp [at0, show ¬ 182 ≤ j by omega]
    | succ l =>
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        show 182*(l+1)+j-182 = 182*l+j by omega, ih (fun b hb => hg b (by simp [hb])) l j hj]
      simp [at0, show 182 ≤ 182*(l+1)+j by omega]

theorem rij_gap (g : List Nat) (hg : ∀ a ∈ g, a < 2^13) (t : Nat) (h : 13 ≤ t % 182) : (rij g).testBit t = false := by
  have := rij_bit g hg (t/182) (t%182) (by omega)
  rw [Nat.div_add_mod] at this
  rw [this]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (at0_lt hg _) (Nat.pow_le_pow_right (by decide) h))

theorem kol_gap (gs : List (List Nat)) (hg : ∀ g ∈ gs, ∀ a ∈ g, a < 2^13) (t : Nat)
    (h : ∀ c, c < gs.length → 14*c ≤ t → 13 ≤ (t-14*c) % 182) : (kol gs).testBit t = false := by
  induction gs generalizing t with
  | nil => change (0:Nat).testBit _ = _; simp
  | cons g gs ih =>
    change (rij g ||| (kol gs <<< 14)).testBit _ = _
    rw [Nat.testBit_or, rij_gap g (hg g (by simp)) t (by simpa using h 0 (by simp) (by omega)), Nat.testBit_shiftLeft]
    by_cases k : 14 ≤ t
    · rw [ih (fun g hg' => hg g (by simp [hg'])) (t-14) (fun c hc hk => by
        have := h (c+1) (by simp; omega) (by omega)
        rwa [show t-14-14*c = t-14*(c+1) by omega])]
      simp
    · simp [k]

theorem kol_bit (gs : List (List Nat)) (hg : ∀ g ∈ gs, ∀ a ∈ g, a < 2^13) (len : gs.length ≤ 13)
    (c l j : Nat) (hc : c < gs.length) (hj : j < 14) :
    (kol gs).testBit (14*(13*l+c)+j) = (at0 (gs[c]) l).testBit j := by
  induction gs generalizing c l with
  | nil => simp at hc
  | cons g gs ih =>
    change (rij g ||| (kol gs <<< 14)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hg' : ∀ g ∈ gs, ∀ a ∈ g, a < 2^13 := fun g h => hg g (by simp [h])
    simp only [List.length_cons] at len hc
    cases c with
    | zero =>
      have : (decide (14*(13*l+0)+j ≥ 14) && (kol gs).testBit (14*(13*l+0)+j-14)) = false := by
        by_cases k : 14*(13*l+0)+j ≥ 14
        · rw [kol_gap gs hg' _ (fun c hc' hk => by omega)]; simp
        · rw [decide_eq_false k]; rfl
      rw [this, show 14*(13*l+0)+j = 182*l+j by omega, rij_bit g (hg g (by simp)) l j (by omega)]
      simp
    | succ c =>
      rw [rij_gap g (hg g (by simp)) _ (by omega), show 14*(13*l+(c+1))+j-14 = 14*(13*l+c)+j by omega,
        ih hg' (by omega) c l (by omega)]
      simp [show 14 ≤ 14*(13*l+(c+1))+j by omega]

theorem of3 {r h z : Bool} (e : (Bool.rec (Bool.rec false r h) true z : Bool) = true) : z = true ∨ (h = true ∧ r = true) := by
  cases z <;> cases h <;> simp_all

theorem schuif_step {t : Nat → Bool} {s P f Q : Nat} (h : schuif t s P (f+1) Q = true) :
    Nat.beq Q 0 = true ∨ (t (Nat.land P Q) = true ∧ schuif t s P f (Nat.shiftRight Q s) = true) := of3 h

theorem schuif_sound {t : Nat → Bool} {s P : Nat} (f : Nat) : ∀ Q, schuif t s P f Q = true →
    ∀ d, t (P &&& (Q >>> (s*d))) = true ∨ Q >>> (s*d) = 0 := by
  induction f with
  | zero => intro Q h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro Q h d
    rcases schuif_step h with e | ⟨k, h⟩
    · right; rw [Nat.eq_of_beq_eq_true e, Nat.zero_shiftRight]
    · cases d with
      | zero => left; rw [Nat.mul_zero, Nat.shiftRight_zero]; exact k
      | succ d =>
        have e := ih _ h d
        rw [show Nat.shiftRight Q s = Q >>> s from rfl, ← Nat.shiftRight_add, show s+s*d = s*(d+1) by rw [Nat.mul_succ, Nat.add_comm]] at e
        exact e

theorem paar {gs : List (List Nat)} (hg : ∀ g ∈ gs, ∀ a ∈ g, a < 2^13) (len : gs.length ≤ 13)
    (kort : kol gs < 2^(14*208)) (h : schuif heel 182 (kol gs) 16 (kol gs >>> 182) = true)
    (c : Nat) (hc : c < gs.length) (l d : Nat) :
    at0 gs[c] l &&& at0 gs[c] (l+d+1) = 0 ∨
      (at0 gs[c] l &&& at0 gs[c] (l+d+1)) &&& ((at0 gs[c] l &&& at0 gs[c] (l+d+1)) - 1) ≠ 0 := by
  have bd : ∀ l, at0 gs[c] l < 2^13 := at0_lt (hg _ (List.getElem_mem hc))
  have next : ∀ j, j < 14 → (kol gs >>> 182 >>> (182*d)).testBit (14*(13*l+c)+j) = (at0 gs[c] (l+d+1)).testBit j := by
    intro j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show 182+(182*d+(14*(13*l+c)+j)) = 14*(13*(l+d+1)+c)+j by omega, kol_bit gs hg len c _ j hc hj]
  rcases schuif_sound 16 _ h d with ok | zero
  · let X := kol gs &&& (kol gs >>> 182 >>> (182*d))
    have small : X < 2^(14*208) := Nat.lt_of_le_of_lt Nat.and_le_left kort
    let f : Nat → Nat := fun i => (X >>> (14*i)) % 2^14
    have fb (i j) (hj : j < 14) : (f i).testBit j = X.testBit (14*i+j) := by
      change ((X >>> (14*i)) % 2^14).testBit j = _
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and]
    have eqX : X = sm f 208 := eq_sm small (fun i _ => Nat.mod_lt _ (by decide)) fun i j _ hj => (fb i j hj).symm
    by_cases li : 13*l+c < 208
    · have fi : f (13*l+c) = at0 gs[c] l &&& at0 gs[c] (l+d+1) := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 14
        · rw [fb _ j hj, Nat.testBit_and, Nat.testBit_and, next j hj, kol_bit gs hg len c l j hc hj]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt Nat.and_le_left (bd l)) (Nat.pow_le_pow_right (by decide) (by omega)))]
      have all13 : ∀ i, i < 208 → f i < 2^13 := by
        intro i _
        have t : (f i).testBit 13 = false := by
          rw [fb i 13 (by decide), Nat.testBit_and]
          by_cases ci : i % 13 < gs.length
          · have := kol_bit gs hg len (i%13) (i/13) 13 ci (by decide)
            rw [Nat.div_add_mod] at this
            rw [this, Nat.testBit_lt_two_pow (at0_lt (hg _ (List.getElem_mem ci)) _)]; rfl
          · rw [kol_gap gs hg _ (fun c' h1 h2 => by omega)]; rfl
        have lt : f i < 2^14 := Nat.mod_lt _ (by decide)
        rw [Nat.testBit_eq_decide_div_mod_eq] at t
        have := of_decide_eq_false t
        omega
      rw [← fi]
      exact heel_sound eqX all13 ok _ li
    · left
      have z : at0 gs[c] l = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 14
        · rw [← kol_bit gs hg len c l j hc hj, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le kort (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bd l) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
      rw [z]; simp
  · left
    have z : at0 gs[c] (l+d+1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 14
      · rw [← next j hj]; change ((kol gs >>> 182) >>> (182*d) = 0) at zero; rw [zero, Nat.zero_testBit, Nat.zero_testBit]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bd _) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
    rw [z]; simp

/-! ## Bladen -/
theorem class_of_pairs : ∀ (g prev : List Nat) (u : Nat), (∀ q ∈ prev, ∀ a ∈ g, compatible q a = true) →
    g.Pairwise (fun q a => compatible q a = true) → classOK g u prev = true
  | [], _, _, _, _ => rfl
  | a :: g, prev, u, h, p => by
    obtain ⟨pa, pg⟩ := List.pairwise_cons.mp p
    rw [classOK, Bool.and_eq_true]
    refine ⟨Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun q hq => h q hq a (by simp))), ?_⟩
    apply class_of_pairs g (a :: prev) _ _ pg
    intro q hq b hb
    rcases List.mem_cons.mp hq with rfl | hq
    · exact pa b hb
    · exact h q hq b (by simp [hb])

def bits (l : List Nat) : Nat := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l
def rijen (gs : List (List Nat)) : Nat := List.rec 0 (fun g _ r => Nat.lor (bits g) r) gs
def lang (gs : List (List Nat)) : Nat := List.rec 0 (fun _ _ n => Nat.succ n) gs

theorem bits_eq (l : List Nat) : bits l = lineBits l := by
  induction l with
  | nil => rfl
  | cons a l ih => change (2^a ||| bits l) = _; rw [ih]; rfl
theorem rijen_eq (gs : List (List Nat)) : rijen gs = paintedBits gs := by
  induction gs with
  | nil => rfl
  | cons g l ih => change (bits g ||| rijen l) = _; rw [ih, bits_eq]; rfl
theorem lang_eq (gs : List (List Nat)) : lang gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g l ih => change Nat.succ (lang l) = _; rw [ih]; rfl
theorem bits_mem (x : Nat) (xs : List Nat) : (bits xs).testBit x = true ↔ x ∈ xs := by
  rw [bits_eq]
  induction xs with
  | nil => simp [lineBits]
  | cons y ys ih =>
    simp only [lineBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,List.mem_cons,decide_eq_true_eq]; grind
theorem painted_mem (x : Nat) (gs : List (List Nat)) : (paintedBits gs).testBit x = true ↔ ∃ g ∈ gs, x ∈ g := by
  induction gs with
  | nil => simp [paintedBits]
  | cons g gs ih => rw [paintedBits, Nat.testBit_or, Bool.or_eq_true, ih, ← bits_eq, bits_mem]; simp

theorem and3 {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by
  cases b <;> simp_all

/-- zelfde oordeel als `fast`, met alle paren tegelijk vergeleken -/
def blad (ms : List Nat) (gs : List (List Nat)) (p b u : Nat) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (schuif heel 182 (kol gs) 16 (Nat.shiftRight (kol gs) 182))
    (Nat.beq (Nat.shiftRight (kol gs) 2912) 0))
    (Nat.beq (Nat.land u (Nat.lor p b)) u))
    (Nat.beq (Nat.land p (bits ms)) (bits ms)))
    (Nat.beq (Nat.shiftRight p 8192) 0))
    (Nat.beq (rijen gs) p))
    (Nat.ble (lang gs) 13)

theorem shr_zero {p n : Nat} (h : Nat.beq (Nat.shiftRight p n) 0 = true) : p < 2^n := by
  have := Nat.eq_of_beq_eq_true h
  change p >>> n = 0 at this
  rw [Nat.shiftRight_eq_div_pow] at this
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).mp this

theorem sub_bits {p q : Nat} (h : Nat.beq (Nat.land p q) q = true) {a : Nat} (ha : q.testBit a = true) : p.testBit a = true := by
  have := congrArg (·.testBit a) (Nat.eq_of_beq_eq_true h)
  change (p &&& q).testBit a = q.testBit a at this
  rw [Nat.testBit_and, ha] at this
  simpa using this

theorem blad_fast {ms gs} {p b u : Nat} (h : blad ms gs p b u = true) :
    (ms.all fun m => decide (m < 8192)) = true ∧ fast ms gs p b u = true := by
  obtain ⟨h1, h⟩ := and3 h
  obtain ⟨h2, h⟩ := and3 h
  obtain ⟨h3, h⟩ := and3 h
  obtain ⟨h4, h⟩ := and3 h
  obtain ⟨h5, h⟩ := and3 h
  obtain ⟨h6, h7⟩ := and3 h
  have len : gs.length ≤ 13 := by rw [← lang_eq]; exact Nat.le_of_ble_eq_true h1
  have pe : paintedBits gs = p := by rw [← rijen_eq]; exact Nat.eq_of_beq_eq_true h2
  have small (a : Nat) (ha : p.testBit a = true) : a < 8192 := by
    rcases Nat.lt_or_ge a 8192 with ok | no
    · exact ok
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (shr_zero h3) (Nat.pow_le_pow_right (by decide) (by omega)))] at ha
    cases ha
  have hg : ∀ g ∈ gs, ∀ a ∈ g, a < 2^13 := fun g hg a ha =>
    small a (by rw [← pe]; exact (painted_mem a gs).mpr ⟨g, hg, ha⟩)
  have inp : ∀ m ∈ ms, p.testBit m = true := fun m hm => sub_bits h4 ((bits_mem m ms).mpr hm)
  have cls : ∀ g ∈ gs, classOK g 0 [] = true := by
    intro g gm
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem gm
    apply class_of_pairs _ _ _ (by simp)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    have t := paar hg len (shr_zero h6) h7 c hc i (j-i-1)
    rw [show i+(j-i-1)+1 = j by omega] at t
    have vi : at0 gs[c] i = gs[c][i] := by simp [at0, List.getElem?_eq_getElem hi]
    have vj : at0 gs[c] j = gs[c][j] := by simp [at0, List.getElem?_eq_getElem hj]
    rw [vi, vj] at t
    have bi := hg _ gm _ (List.getElem_mem hi)
    have bj := hg _ gm _ (List.getElem_mem hj)
    unfold compatible
    rcases t with t | t
    · simp [t]
    · simp [t, show gs[c][i] < 8192 from bi, show gs[c][j] < 8192 from bj]
  constructor
  · rw [List.all_eq_true]; exact fun m hm => decide_eq_true (small m (inp m hm))
  · simp only [fast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨len, List.all_eq_true.mpr cls⟩, pe⟩, List.all_eq_true.mpr inp⟩, Nat.eq_of_beq_eq_true h5⟩

theorem accepts_of_blad {ms gs} {p b u : Nat} (hu : shorts.all u.testBit = true) (hb : Excludes ms b)
    (h : blad ms gs p b u = true) : accepts ms gs p = true :=
  accepts_of_fast hu hb (blad_fast h).2

end
end EFLSnel
