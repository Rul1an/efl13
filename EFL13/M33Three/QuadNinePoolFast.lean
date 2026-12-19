module
public import EFL13.M33Three.QuadNineCheck7
/-!
# `OK` met bitmaskers controleren

De gevraagde eigenschap `OK` gaat over vier kleine verzamelingen cellen. Hier is elke verzameling
één getal (cel `(p,s)` is bit `16*p+s`). `ok_fast` bewijst dat de getallencontrole volstaat.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.Fork7.Fast
open LL Finset
open Stripe3 (edges)

noncomputable def allR {X : Type} (p : X → Bool) (l : List X) : Bool :=
  List.rec true (fun x _ r => Bool.rec false r (p x)) l
theorem allR_iff {X : Type} (p : X → Bool) (l : List X) : allR p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [show allR p [] = true from rfl]
  | cons a l ih =>
    change (Bool.rec false (allR p l) (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]
theorem and_rec {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by
  cases b <;> simp_all

def put (z : Cell) (r : ℕ) : ℕ := Nat.lor (Nat.pow 2 (Nat.add (Nat.mul 16 z.1.val) z.2.val)) r
instance : LeftCommutative put := ⟨fun a b r => by
  change 2^_ ||| (2^_ ||| r) = 2^_ ||| (2^_ ||| r)
  rw [← Nat.or_assoc, Nat.or_comm (2^_), Nat.or_assoc]⟩
def code (W : Board) : ℕ := W.val.foldr put 0
theorem put_bit {p q : Point} {s t : Shade} {r : ℕ} (h : r.testBit (16*p.val+s.val) = true ∨ (p,s) = (q,t)) :
    (put (q,t) r).testBit (16*p.val+s.val) = true := by
  change (2^(16*q.val+t.val) ||| r).testBit _ = true
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
  rcases h with h | h
  · exact Or.inr h
  · cases h; simp
theorem code_bit {W : Board} {z : Cell} (h : z ∈ W) : (code W).testBit (16*z.1.val+z.2.val) = true := by
  have key : ∀ m : Multiset Cell, z ∈ m → (m.foldr put 0).testBit (16*z.1.val+z.2.val) = true := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      intro h
      rw [Multiset.foldr_cons]
      rcases Multiset.mem_cons.mp h with rfl | h
      · exact put_bit (Or.inr rfl)
      · exact put_bit (Or.inl (ih h))
  exact key W.val h

/-- kleuren die in punt `p` al bezet zijn, plus kleur 8 -/
noncomputable def used (c : ℕ → Shade) (es : List ℕ) (p : ℕ) : ℕ :=
  List.rec 256 (fun m _ r => Bool.rec r (Nat.lor (Nat.pow 2 (c m).val) r) (Nat.beq (Nat.land (Nat.shiftRight m p) 1) 1)) es
theorem used_top (c : ℕ → Shade) (es : List ℕ) (p : ℕ) : (used c es p).testBit 8 = true := by
  induction es with
  | nil => exact (by decide : Nat.testBit 256 8 = true)
  | cons m es ih =>
    change (Bool.rec (used c es p) (2^(c m).val ||| used c es p) _ : ℕ).testBit 8 = true
    cases Nat.beq (Nat.land (Nat.shiftRight m p) 1) 1
    · exact ih
    · simp [Nat.testBit_or, ih]
theorem used_bit {c : ℕ → Shade} {es : List ℕ} {p m : ℕ} (h : m ∈ es) (b : m.testBit p = true) :
    (used c es p).testBit (c m).val = true := by
  induction es with
  | nil => simp at h
  | cons x es ih =>
    change (Bool.rec (used c es p) (2^(c x).val ||| used c es p) (Nat.beq (Nat.land (Nat.shiftRight x p) 1) 1) : ℕ).testBit _ = true
    rcases List.mem_cons.mp h with rfl | h
    · have : Nat.land (Nat.shiftRight m p) 1 = 1 := by
        change (m >>> p) &&& 1 = 1
        rw [Nat.and_one_is_mod]
        have := b
        rw [Nat.testBit_eq_decide_div_mod_eq] at this
        rw [Nat.shiftRight_eq_div_pow]; simpa using this
      rw [this]
      change (2^(c m).val ||| used c es p).testBit _ = true
      simp [Nat.testBit_or]
    · cases Nat.beq (Nat.land (Nat.shiftRight x p) 1) 1
      · exact ih h
      · change (2^(c x).val ||| used c es p).testBit _ = true
        simp [Nat.testBit_or, ih h]

def nine : List ℕ := [0,1,2,3,4,5,6,7,8]
noncomputable def field (K p : ℕ) : ℕ := Nat.land (Nat.shiftRight K (Nat.mul 16 p)) 511
/-- per punt: geen bezette kleur, hoogstens één kleur, en geen kleur van een eerder punt -/
noncomputable def rows (c : ℕ → Shade) (es : List ℕ) (K : ℕ) (ps : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ r acc => Bool.rec false (Bool.rec false (r (Nat.lor acc (field K p)))
    (Nat.beq (Nat.land (field K p) (Nat.sub (field K p) 1)) 0))
    (Nat.beq (Nat.land (field K p) (Nat.lor acc (used c es p))) 0)) ps

theorem field_bit (K p s : ℕ) (hs : s < 9) : (field K p).testBit s = K.testBit (16*p+s) := by
  change ((K >>> (16*p)) &&& 511).testBit s = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (511:ℕ) = 2^9-1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hs]
theorem one_bit : ∀ x < 512, x &&& (x-1) = 0 → ∀ s < 9, ∀ t < 9, x.testBit s = true → x.testBit t = true → s = t := by
  have h : ∀ x : Fin 512, (x.val &&& (x.val-1) == 0) = true → ∀ s t : Fin 9,
      (!x.val.testBit s.val || !x.val.testBit t.val || s == t) = true := by decide +kernel
  intro x hx e s hs t ht a b
  have := h ⟨x,hx⟩ (beq_iff_eq.mpr e) ⟨s,hs⟩ ⟨t,ht⟩
  simpa [a, b] using this
theorem bits_off {a b j : ℕ} (h : Nat.beq (Nat.land a b) 0 = true) (x : a.testBit j = true) : b.testBit j = false := by
  have := congrArg (Nat.testBit · j) (show a &&& b = 0 from Nat.eq_of_beq_eq_true h)
  simpa [Nat.testBit_and, x] using this

theorem rows_ok {c : ℕ → Shade} {es : List ℕ} {K : ℕ} : ∀ (ps : List ℕ) (acc : ℕ), rows c es K ps acc = true →
    ∀ p ∈ ps, ∀ s < 9, K.testBit (16*p+s) = true →
      acc.testBit s = false ∧ (used c es p).testBit s = false ∧ (∀ t < 9, K.testBit (16*p+t) = true → s = t) ∧
      (∀ q ∈ ps, K.testBit (16*q+s) = true → p = q)
  | [], _, _, p, hp, _, _, _ => by simp at hp
  | x :: ps, acc, ok, p, hp, s, hs, b => by
    obtain ⟨a1, ok⟩ := and_rec ok
    obtain ⟨a2, rest⟩ := and_rec ok
    have rest : rows c es K ps (acc ||| field K x) = true := rest
    have lt : field K x < 512 := Nat.lt_succ_of_le Nat.and_le_right
    have head (s) (hs : s < 9) (b : K.testBit (16*x+s) = true) : acc.testBit s = false ∧ (used c es x).testBit s = false := by
      have := bits_off a1 (by rw [field_bit _ _ _ hs]; exact b)
      change (acc ||| used c es x).testBit s = false at this
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this
    have later (q) (hq : q ∈ ps) (s) (hs : s < 9) (b : K.testBit (16*q+s) = true) : acc.testBit s = false ∧ K.testBit (16*x+s) = false := by
      have := (rows_ok ps _ rest q hq s hs b).1
      rw [Nat.testBit_or, Bool.or_eq_false_iff, field_bit _ _ _ hs] at this
      exact this
    by_cases e : p = x
    · subst e
      refine ⟨(head s hs b).1, (head s hs b).2, ?_, ?_⟩
      · intro t ht d
        exact one_bit _ lt (Nat.eq_of_beq_eq_true a2) s hs t ht (by rw [field_bit _ _ _ hs]; exact b) (by rw [field_bit _ _ _ ht]; exact d)
      · intro q hq d
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · rw [(later q hq s hs d).2] at b; cases b
    · have hp' := (List.mem_cons.mp hp).resolve_left e
      obtain ⟨_, r2, r3, r4⟩ := rows_ok ps _ rest p hp' s hs b
      refine ⟨(later p hp' s hs b).1, r2, r3, ?_⟩
      intro q hq d
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [(later p hp' s hs b).2] at d; cases d
      · exact r4 q hq d

/-- paren lijnen met dezelfde kleur -/
noncomputable def pair (roots : List ℕ) (B : OptionSet) (c : ℕ → Shade) (a b : ℕ) : Bool :=
  Bool.rec true (Bool.rec (Bool.rec false
    (Bool.or (roots.contains a) (Bool.or (roots.contains b) (Bool.or (B.contains (a,b)) (B.contains (b,a)))))
      (Nat.beq (Nat.land a b) 0)) true (Nat.beq a b)) (Nat.beq (c a).val (c b).val)
noncomputable def tri (roots : List ℕ) (B : OptionSet) (c : ℕ → Shade) (es : List ℕ) : Bool :=
  List.rec true (fun a t r => Bool.rec false (Bool.rec false r (allR (pair roots B c a) t))
    (Bool.or (roots.contains a) (Bool.not (Nat.beq (c a).val 8)))) es

def Pair (roots : List ℕ) (B : OptionSet) (c : ℕ → Shade) (a b : ℕ) : Prop :=
  a ≠ b → c a = c b → a &&& b = 0 ∧ (a ∉ roots → b ∉ roots → (a,b) ∈ B ∨ (b,a) ∈ B)
theorem pair_ok {roots : List ℕ} {B : OptionSet} {c : ℕ → Shade} {a b : ℕ} (h : pair roots B c a b = true) : Pair roots B c a b := by
  intro ne eq
  unfold pair at h
  have e1 : Nat.beq (c a).val (c b).val = true := by rw [eq]; exact Nat.beq_refl _
  have e2 : Nat.beq a b = false := by
    cases q : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true q) ne
  rw [e1, e2] at h
  obtain ⟨x, y⟩ := and_rec h
  refine ⟨Nat.eq_of_beq_eq_true x, fun ha hb => ?_⟩
  simpa [ha, hb] using y
theorem tri_ok {roots : List ℕ} {B : OptionSet} {c : ℕ → Shade} : ∀ {es : List ℕ}, tri roots B c es = true →
    (∀ a ∈ es, a ∉ roots → c a ≠ 8) ∧ ∀ a ∈ es, ∀ b ∈ es, Pair roots B c a b
  | [], _ => by simp
  | x :: es, h => by
    obtain ⟨h1, h⟩ := and_rec h
    obtain ⟨h2, h3⟩ := and_rec h
    obtain ⟨i1, i2⟩ := tri_ok h3
    rw [allR_iff] at h2
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · intro n e
        have q : Nat.beq (c a).val 8 = true := by rw [e]; rfl
        rw [q] at h1
        simp [n] at h1
      · exact i1 a ha
    · intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact fun n => absurd rfl n
      · exact pair_ok (h2 b hb')
      · intro ne eq
        obtain ⟨x, y⟩ := pair_ok (h2 a ha') (Ne.symm ne) eq.symm
        exact ⟨by rw [Nat.and_comm]; exact x, fun p q => (y q p).symm⟩
      · exact i2 a ha' b hb'

noncomputable def sets (c : ℕ → Shade) (es : List ℕ) (W : Fin 4 → Board) : Bool :=
  allR (fun i => Bool.rec false (Bool.rec false (Nat.ble 7 (W i).val.card) (rows c es (code (W i)) nine 0))
    (Nat.beq (Nat.shiftRight (code (W i)) 144) 0)) [0,1,2,3]
noncomputable def fast (roots : Rep) (B : OptionSet) (c : ℕ → Shade) (W : Fin 4 → Board) : Bool :=
  Bool.rec false (Bool.rec false (allR (fun p : Fin 4 × Fin 4 => Nat.beq (Nat.land (code (W p.1)) (code (W p.2))) 0)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]) (sets c (edges roots) W)) (tri roots B c (edges roots))

theorem inNine : ∀ p : Point, p.val < 9 → p ∈ firstNine := by decide
theorem ok_fast {roots : Rep} {B : OptionSet} {c : ℕ → Shade} {W : Fin 4 → Board}
    (h : fast roots B c W = true) : OK roots B c W := by
  obtain ⟨h1, h⟩ := and_rec h
  obtain ⟨h2, h3⟩ := and_rec h
  obtain ⟨t1, t2⟩ := tri_ok h1
  have each (i : Fin 4) : (code (W i)) >>> 144 = 0 ∧ rows c (edges roots) (code (W i)) nine 0 = true ∧ 7 ≤ (W i).card := by
    have := (allR_iff _ _).mp h2 i (by revert i; decide)
    obtain ⟨a, b⟩ := and_rec this
    obtain ⟨b, d⟩ := and_rec b
    exact ⟨Nat.eq_of_beq_eq_true a, b, Nat.le_of_ble_eq_true d⟩
  have low (i) {z : Cell} (hz : z ∈ W i) : z.1.val < 9 := by
    by_contra no
    have b := code_bit hz
    have := congrArg (Nat.testBit · (16*z.1.val+z.2.val-144)) (each i).1
    simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
    rw [show 144 + (16*z.1.val+z.2.val-144) = 16*z.1.val+z.2.val by omega, b] at this
    cases this
  have mem9 {k : ℕ} (h : k < 9) : k ∈ nine := by
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false]; omega
  have info (i) {z : Cell} (hz : z ∈ W i) := rows_ok nine 0 (each i).2.1 z.1.val (mem9 (low i hz)) z.2.val z.2.isLt (code_bit hz)
  have apart (i j : Fin 4) (ne : i ≠ j) : code (W i) &&& code (W j) = 0 := by
    have g (p) (hp : p ∈ [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]) : code (W p.1) &&& code (W p.2) = 0 :=
      Nat.eq_of_beq_eq_true ((allR_iff _ _).mp h3 p hp)
    have all : ∀ i j : Fin 4, i ≠ j → (i,j) ∈ [((0:Fin 4),(1:Fin 4)),(0,2),(0,3),(1,2),(1,3),(2,3)] ∨
      (j,i) ∈ [((0:Fin 4),(1:Fin 4)),(0,2),(0,3),(1,2),(1,3),(2,3)] := by decide
    rcases all i j ne with q | q
    · exact g _ q
    · rw [Nat.and_comm]; exact g _ q
  refine ⟨fun a ha b hb ne e => (t2 a ha b hb ne e).1, fun a ha na => ⟨t1 a ha na, fun b hb nb ne e => (t2 a ha b hb ne e).2 na nb⟩,
    ?_, ?_, ?_, fun i => (each i).2.2⟩
  · intro i z hz
    obtain ⟨_, u, _, _⟩ := info i hz
    refine ⟨inNine _ (low i hz), ?_, ?_⟩
    · intro e
      rw [show z.2.val = 8 by rw [e]; rfl, used_top] at u
      cases u
    · intro m hm b e
      rw [← e, used_bit hm b] at u
      cases u
  · intro i v hv w hw h
    obtain ⟨_, _, a, b⟩ := info i hv
    rcases h with h | h
    · exact Prod.ext h (Fin.ext (a w.2.val w.2.isLt (by rw [h]; exact code_bit hw)))
    · exact Prod.ext (Fin.ext (b w.1.val (mem9 (low i hw)) (by rw [h]; exact code_bit hw))) h
  · intro i j v hv hw
    by_contra ne
    have := congrArg (Nat.testBit · (16*v.1.val+v.2.val)) (apart i j ne)
    simp [Nat.testBit_and, code_bit hv, code_bit hw] at this
end EFL13M33Three.QuadNine.Fork7.Fast
