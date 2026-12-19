module
public import EFL13.M33Three.ReciprocalPairAll
public import EFL13.LaneWords
/-!
# Alle paren van rijen in één tabel

`together` controleert alle paren `(r,s)` tegelijk, met één strook per paar. `togetherOK` geeft
dezelfde uitspraak als `runAllOK` voor `rowMasks`.
-/
@[expose] public section
/-! Alle paren van rijen tegelijk: één strook per paar `(r,s)`. -/
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFLLanes
set_option maxHeartbeats 3200000

noncomputable def allR {Y : Type} (p : Y → Bool) (l : List Y) : Bool := List.rec true (fun a _ r => Bool.rec false r (p a)) l
theorem allR_iff {Y : Type} (p : Y → Bool) (l : List Y) : allR p l = true ↔ ∀ y ∈ l, p y = true := by
  induction l with
  | nil => simp [show allR p [] = true from rfl]
  | cons a l ih =>
    change (Bool.rec false (allR p l) (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]

/-- schaduw `t` van een gepakt woord -/
def part (h t p : Nat) : Nat := Nat.land (Nat.shiftRight p (Nat.mul h t)) (Nat.sub (Nat.pow 2 h) 1)

/-- één ronde van de drietelling, met alle tussengetallen uitgerekend -/
noncomputable def round (full a b c u : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  force (Nat.xor full (Nat.land full u)) fun v =>
  force (Nat.lor c (Nat.land b v)) fun c' => force (Nat.lor b (Nat.land a v)) fun b' => force (Nat.lor a v) fun a' => k a' b' c'

noncomputable def scan (full : Nat) (U : Nat → Nat) (ts : List Nat) : Nat → Nat → Nat → (Nat → Bool) → Bool :=
  List.rec (fun _ _ c k => k c) (fun t _ r a b c k => force (U t) fun u => round full a b c u fun a' b' c' => r a' b' c' k) ts

noncomputable def final (full top both c : Nat) : Bool :=
  force (Nat.land both c) fun p => Nat.beq (Nat.land (Nat.add (Nat.land p (Nat.add p full)) full) top) top

/-- een gepakt woord van negen tinten, afgekapt op `9*h` bits -/
def word (h p : Nat) : Nat := Nat.land p (Nat.sub (Nat.pow 2 (Nat.mul 9 h)) 1)

noncomputable def pairAll (D : Stripe3.Board) (d : Nat) (X Y : List Rep) : Bool :=
  force D.w fun h => force (Nat.succ h) fun w => force (Nat.mul w Y.length) fun W =>
  Bool.rec false (
  whole W (fun _ => 1) d X fun ox => whole w (fun _ => 1) d Y fun oy =>
  whole W (fun r => word h (Stripe3.pack D r)) d X fun px => whole W (fun r => part h 0 (possible D r)) d X fun qx =>
  whole w (fun r => part h 0 (possible D r)) d Y fun qy =>
  force (Nat.mul ox oy) fun one => force (Nat.mul one (Nat.sub (Nat.pow 2 h) 1)) fun full =>
  force (Nat.mul ox (Nat.sub (Nat.pow 2 h) 1)) fun fx =>
  scan full (fun t => Nat.lor (Nat.mul (Nat.land (Nat.shiftRight px (Nat.mul h t)) fx) oy)
      (whole w (fun s => part h t (Stripe3.pack D s)) d Y fun py => Nat.mul ox py)) [0,1,2,3,4,5,6,7,8] 0 0 0 fun c =>
    final full (Nat.mul one (Nat.pow 2 h))
      (Nat.land (Nat.mul qx oy) (Nat.mul ox qy)) c) (Nat.ble (Nat.mul 9 w) W)

/-- dezelfde telling voor één paar -/
def step (F v : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let y := F ^^^ (F &&& v); (x.1 ||| y, x.2.1 ||| (x.1 &&& y), x.2.2 ||| (x.2.1 &&& y))

variable {X : Type} {l : List X} {W : Nat}
theorem scan_is {full F : Nat} (hF : Is W l full (fun _ => F)) {U : Nat → Nat} {u : Nat → X → Nat} :
    ∀ (ts : List Nat), (∀ t ∈ ts, Is W l (U t) (u t)) → ∀ {a b c : Nat} {x : X → Nat × Nat × Nat},
    Is W l a (fun i => (x i).1) → Is W l b (fun i => (x i).2.1) → Is W l c (fun i => (x i).2.2) → ∀ {k : Nat → Bool},
    scan full U ts a b c k = true →
      ∃ c', k c' = true ∧ Is W l c' (fun i => (ts.foldl (fun x t => step F (u t i) x) (x i)).2.2)
  | [], _, a, b, c, x, _, _, hc, k, h => ⟨c, h, hc⟩
  | t :: ts, hU, a, b, c, x, ha, hb, hc, k, h => by
    change force (U t) (fun u => round full a b c u fun a' b' c' => scan full U ts a' b' c' k) = true at h
    simp only [round, force_eq] at h
    have hv := hF.xor (hF.land (hU t (by simp)))
    exact scan_is hF ts (fun s hs => hU s (by simp [hs])) (x := fun i => step F (u t i) (x i))
      (ha.lor hv) (hb.lor (ha.land hv)) (hc.lor (hb.land hv)) h

theorem part_bit (h t p i : Nat) : (part h t p).testBit i = (p.testBit (h*t+i) && decide (i < h)) := by
  change ((p >>> (h*t)) &&& (2^h-1)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
theorem part_lt (h t p : Nat) : part h t p < 2^h :=
  Nat.lt_of_le_of_lt (Nat.and_le_right : _ &&& (2^h-1) ≤ _) (Nat.sub_lt (Nat.two_pow_pos h) (by decide))

theorem pairAllOK {D : Stripe3.Board} {d : Nat} {X Y : List Rep} (ok : pairAll D d X Y = true) :
    ∀ r ∈ X, ∀ s ∈ Y, hits D r s := by
  intro r hr s hs
  simp only [pairAll, force_eq, whole_eq] at ok
  obtain ⟨big, ok⟩ : Nat.ble (Nat.mul 9 (Nat.succ D.w)) (Nat.mul (Nat.succ D.w) Y.length) = true ∧ _ := by
    cases g : Nat.ble (Nat.mul 9 (Nat.succ D.w)) (Nat.mul (Nat.succ D.w) Y.length) with
    | false => rw [g] at ok; cases ok
    | true => rw [g] at ok; exact ⟨rfl, ok⟩
  have big := Nat.le_of_ble_eq_true big
  let h := D.w
  let w := h+1
  let l : List (Rep × Rep) := X ×ˢ Y
  have lt {x : Nat} (a : x < 2^h) : x < 2^w := Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
  have F1 : 2^h - 1 < 2^h := Nat.sub_lt (Nat.two_pow_pos h) (by decide)
  have hone : Is w l _ (fun _ => 1) := one_prod (W := w) (a := X) (b := Y) (by omega)
  have hfull := hone.const (2^h-1) (lt F1)
  have hL (p : Rep → Nat) (t : Nat) := Is.fst (W := w) (a := X) (b := Y) (f := fun r => part h t (p r)) rfl
    (fun _ _ => lt (part_lt _ _ _)) rfl
  have big : 9 * (h+1) ≤ w * Y.length := big
  have wide (t : Nat) (ht : t < 9) : Nat.land (Nat.shiftRight (pk (w * Y.length) (fun r => word h (Stripe3.pack D r)) X) (h*t))
      (Nat.mul (pk (w * Y.length) (fun _ => 1) X) (2^h-1)) = pk (w * Y.length) (fun r => part h t (Stripe3.pack D r)) X := by
    have le : h*t + h ≤ 9*h := by
      have := Nat.mul_le_mul_left h (show t+1 ≤ 9 by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hv : Is (w * Y.length) X _ (fun r => word h (Stripe3.pack D r)) := Is.of _ fun r _ =>
      Nat.lt_of_le_of_lt (Nat.and_le_right : _ &&& (2^(9*h)-1) ≤ _) (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have ho : Is (w * Y.length) X _ (fun _ => 1) := Is.of _ fun _ _ => Nat.one_lt_two_pow (by omega)
    have small : 2^h-1 < 2^(w * Y.length - h*t) := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos h) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine (hv.field (h*t) (2^h-1) (by omega) small (ho.const _ (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))))).1.trans
      (pk_congr fun r _ => ?_)
    apply Nat.eq_of_testBit_eq; intro i
    have e : ((word h (Stripe3.pack D r) >>> (h*t)) &&& (2^h-1)).testBit i =
        (((Stripe3.pack D r).testBit (h*t+i) && decide (h*t+i < 9*h)) && decide (i < h)) := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      change ((Stripe3.pack D r &&& (2^(9*h)-1)).testBit _ && _) = _
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rw [e, part_bit]
    by_cases hi : i < h
    · simp [hi, show h*t+i < 9*h by omega]
    · simp [hi]
  have hR (p : Rep → Nat) (t : Nat) := Is.snd (W := w) (a := X) (Is.of (W := w) (l := Y) (fun r => part h t (p r))
    (fun _ _ => lt (part_lt _ _ _))) rfl
  obtain ⟨c, hc, cis⟩ := scan_is hfull _ (u := fun t x => part h t (Stripe3.pack D x.1) ||| part h t (Stripe3.pack D x.2))
    (fun t ht => by
      have e := wide t (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
      have g := (hL (Stripe3.pack D) t).lor (hR (Stripe3.pack D) t)
      rw [← e] at g
      exact g) (x := fun _ => (0,0,0))
    (zero_is l) (zero_is l) (zero_is l) ok
  simp only [final, force_eq] at hc
  have hp := ((hL (possible D) 0).land (hR (possible D) 0)).land cis
  have pl (x : Rep × Rep) : (part h 0 (possible D x.1) &&& part h 0 (possible D x.2)) < 2^h :=
    Nat.lt_of_le_of_lt Nat.and_le_left (part_lt _ _ _)
  have sum {p : Nat} (a : p < 2^h) : p + (2^h-1) < 2^w := by
    have : 2^w = 2^h + 2^h := by simp only [w, Nat.pow_succ]; omega
    omega
  have hq := hp.land (hp.add hfull (fun x _ => sum (Nat.lt_of_le_of_lt Nat.and_le_left (pl x))))
  have ht := hone.const (2^h) (Nat.pow_lt_pow_right (by decide) (by omega))
  have fin := ((hq.add hfull (fun x _ => sum (Nat.lt_of_le_of_lt Nat.and_le_left
    (Nat.lt_of_le_of_lt Nat.and_le_left (pl x))))).land ht).eq ht (Nat.eq_of_beq_eq_true hc) (r,s)
    (List.mem_product.mpr ⟨hr, hs⟩)
  -- twee verschillende bits
  let q := part h 0 (possible D r) &&& part h 0 (possible D s) &&&
    ([0,1,2,3,4,5,6,7,8].foldl (fun x t => step (2^h-1) (part h t (Stripe3.pack D r) ||| part h t (Stripe3.pack D s)) x) (0,0,0)).2.2
  have qm : q &&& (2^h-1) = q := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (pl (r,s)))
  have hbit : (twoFlags h [(0,0)] q).testBit ((h+1)*0+h) = true := by
    have m1 : Batch.pack (h+1) (fun _ => 2^h-1) [((0,0) : Card10)] = 2^h-1 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < h+1
      · rw [Batch.pack, Batch.low _ _ hi]
      · obtain ⟨j, rfl⟩ : ∃ j, i = (h+1)+j := ⟨i-(h+1), by omega⟩
        rw [Batch.pack, Batch.high, Nat.testBit_two_pow_sub_one]
        simp only [Batch.pack, Nat.zero_testBit]
        simp; omega
    simp only [twoFlags, m1, qm, Nat.mul_zero, Nat.zero_add]
    have g := congrArg (fun n : Nat => n.testBit h) fin
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at g
    exact g
  obtain ⟨i, hi, j, hj, ne, a, b⟩ := twoFlags_sound (h := h) (Z := [(0,0)]) (j := 0) (by simp) hbit
  rw [Nat.mul_zero, Nat.zero_add] at a b
  have back (k : Nat) (hk : k < h) (a : q.testBit k = true) : (pairSignal D r s).testBit k = true := by
    have ga (t : Nat) : (2^h-1) ^^^ ((2^h-1) &&& (part h t (Stripe3.pack D r) ||| part h t (Stripe3.pack D s))) =
        gaps D (Stripe3.pack D r ||| Stripe3.pack D s) t := by
      apply Nat.eq_of_testBit_eq; intro i
      unfold gaps Stripe3.full
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, part_bit, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      change _ = (decide (i < h) ^^ (decide (i < h) && ((Stripe3.pack D r).testBit (h*t+i) || (Stripe3.pack D s).testBit (h*t+i))))
      cases decide (i < h) <;> simp
    simp only [q, Nat.testBit_and, Bool.and_eq_true, part_bit, hk, decide_true, and_true, Nat.mul_zero, Nat.zero_add] at a
    have both : (possible D r &&& possible D s).testBit k = true := by
      rw [Nat.testBit_and, a.1.1, a.1.2]; rfl
    unfold pairSignal
    split
    · exact both
    · rw [Nat.testBit_and, both, Bool.true_and]
      have := a.2
      simp only [List.foldl, step, ga] at this
      simpa only [tripleScan] using this
  exact ⟨i, hi, j, hj, ne, back i hi a, back j hj b⟩
end EFL13M33Three.QuadNine.Walk10.Few

/-! Dezelfde rijen als `Pool.grow`, opgesomd langs de beschikbare punten. -/
namespace EFL13M33Three.QuadNine.Walk10.Few
open EFLLanes
set_option maxHeartbeats 3200000

/-- de punten die met `v` in een verboden lijn liggen -/
noncomputable def near (v : Nat) (roots : List Nat) : Nat :=
  List.rec 0 (fun r _ s => Nat.lor (Nat.mul r (Nat.land (Nat.shiftRight r v) 1)) s) roots
noncomputable def open1 (roots : List Nat) (v : Nat) : Nat :=
  Nat.land (Nat.sub 1023 (Nat.pow 2 v)) (Nat.xor 1023 (Nat.land 1023 (near v roots)))
noncomputable def table (roots : List Nat) (k : List Nat → Nat → Bool) : Bool := k roots 0

/-- loop alle bits van `s` af, van hoog naar laag -/
noncomputable def loop {α : Type} (g : Nat → α → α) (f : Nat) : Nat → α → α :=
  Nat.rec (fun _ t => t) (fun _ r s t => force s fun s =>
    Bool.rec (force (Nat.log2 s) fun h => r (Nat.sub s (Nat.pow 2 h)) (g h t)) t (Nat.beq s 0)) f

theorem loop_keep {α : Type} (P : α → Prop) {g : Nat → α → α} (hg : ∀ j t, P t → P (g j t)) :
    ∀ f s t, P t → P (loop g f s t) := by
  intro f
  induction f with
  | zero => intro s t h; exact h
  | succ f ih =>
    intro s t h
    change P (force s fun s => Bool.rec (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t)) t (Nat.beq s 0))
    rw [force_eq]
    cases Nat.beq s 0 with
    | true => exact h
    | false => rw [force_eq]; exact ih _ _ (hg _ _ h)

theorem loop_hit {α : Type} (P : α → Prop) {g : Nat → α → α} (hg : ∀ j t, P t → P (g j t)) {j : Nat}
    (hj : ∀ t, P (g j t)) : ∀ f s t, s < 2^f → s.testBit j = true → P (loop g f s t) := by
  intro f
  induction f with
  | zero => intro s t hs b; rw [show s = 0 by simpa using hs] at b; simp at b
  | succ f ih =>
    intro s t hs b
    change P (force s fun s => Bool.rec (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t)) t (Nat.beq s 0))
    rw [force_eq]
    have pos : s ≠ 0 := by rintro rfl; simp at b
    have : Nat.beq s 0 = false := by cases s with | zero => exact absurd rfl pos | succ s => rfl
    rw [this]
    change P (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t))
    rw [force_eq]
    let h := Nat.log2 s
    have lo : 2^h ≤ s := Nat.log2_self_le pos
    have hi : s < 2^(h+1) := Nat.lt_log2_self
    by_cases e : j = h
    · exact loop_keep P hg _ _ _ (by rw [show Nat.log2 s = j from e.symm]; exact hj t)
    · have jh : j < h := by
        by_contra no
        have : s.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this] at b; cases b
      have small : s - 2^h < 2^h := by rw [Nat.pow_succ] at hi; omega
      have hf : h ≤ f := by
        by_contra no
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show f+1 ≤ h by omega)
        omega
      refine ih _ _ (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) hf)) ?_
      change (s - 2^h).testBit j = true
      rw [show s = 2^h * 1 + (s - 2^h) by omega, Nat.testBit_two_pow_mul_add _ small] at b
      simpa [jh] using b

theorem find_same {p q : Nat → Bool} : ∀ l : List Nat, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp), find_same l fun x hx => h x (by simp [hx])]

noncomputable def piv (m : Nat) : Nat :=
  force (Nat.land m 1023) fun m => Nat.log2 (Nat.land m (Nat.xor m (Nat.pred m)))
theorem piv_eq (m : Nat) : pivot m = piv m := by
  have a : pivot m = pivot (m &&& 1023) := by
    unfold pivot
    refine congrArg (fun o : Option Nat => o.getD 0) (find_same _ ?_)
    intro x hx
    rw [Nat.testBit_and, show (1023:Nat) = 2^10-1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [List.mem_range.mp hx]
  have b : ∀ m < 1024, pivot m = force m fun m => Nat.log2 (Nat.land m (Nat.xor m (Nat.pred m))) := by decide +kernel
  rw [a]; exact b _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- `T` bevat per punt `v` de toegestane buren, tien bits per punt -/
noncomputable def gr (T : Nat) (q : Nat) : Nat → Nat → (List Nat → List Nat) → List (List Nat) → List (List Nat) :=
  Nat.rec (fun k _ p t => Nat.rec (p [] :: t) (fun _ _ => t) k)
    (fun q r k m p t => Nat.rec (p [] :: t) (fun k _ =>
      force m fun m => force (piv m) fun v => force (Nat.pow 2 v) fun b => force (Nat.xor m b) fun m' =>
      Bool.rec (motive := fun _ => List (List Nat) → List (List Nat)) (fun t => t) (fun t => r (Nat.succ k) m' p t) (Nat.ble (Nat.succ k) q)
        (Bool.rec
          (loop (fun w t => r k (Nat.xor m' (Nat.pow 2 w)) (fun l => p (Nat.add b (Nat.pow 2 w) :: l)) t) 10
            (Nat.land (Nat.land m (Nat.shiftRight T (Nat.mul 10 v))) 1023) t)
          t (Nat.beq (Nat.land m b) 0))) k) q

noncomputable def nbr (roots : List Nat) : Nat :=
  List.rec 0 (fun v _ s => Nat.lor (Nat.shiftLeft (open1 roots v) (Nat.mul 10 v)) s) [0,1,2,3,4,5,6,7,8,9]
noncomputable def rows (roots : List Nat) (x : Nat) : List (List Nat) :=
  force (nbr roots) fun T => gr T (Nat.sub 10 x) x 1023 (fun l => l) []

theorem open1_lt (roots : List Nat) (v : Nat) : open1 roots v < 2^10 :=
  Nat.lt_of_le_of_lt (Nat.and_le_left : _ ≤ 1023 - 2^v) (by have := Nat.two_pow_pos v; omega)

theorem near_bit (v w : Nat) : ∀ roots : List Nat, (near v roots).testBit w = true →
    ∃ r ∈ roots, r.testBit v = true ∧ r.testBit w = true
  | [], h => by rw [show near v [] = 0 from rfl] at h; simp at h
  | r :: roots, h => by
    change (r * ((r >>> v) &&& 1) ||| near v roots).testBit w = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h
      have b : r.testBit v = decide (r / 2^v % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      rcases Nat.mod_two_eq_zero_or_one (r / 2^v) with z | z
      · rw [z, Nat.mul_zero] at h; simp at h
      · rw [z, Nat.mul_one] at h; exact ⟨r, by simp, by simp [b, z], h⟩
    · obtain ⟨r', a, b, c⟩ := near_bit v w roots h
      exact ⟨r', by simp [a], b, c⟩

theorem nbr_bit (roots : List Nat) (v w : Nat) (hw : w < 10) : ∀ l : List Nat,
    (List.rec 0 (fun v _ s => Nat.lor (Nat.shiftLeft (open1 roots v) (Nat.mul 10 v)) s) l : Nat).testBit (10*v+w) =
      (decide (v ∈ l) && (open1 roots v).testBit w)
  | [] => by simp
  | i :: l => by
    change ((open1 roots i <<< (10*i)) ||| (List.rec 0 (fun v _ s => Nat.lor (Nat.shiftLeft (open1 roots v) (Nat.mul 10 v)) s) l : Nat)).testBit _ = _
    rw [Nat.testBit_or, nbr_bit roots v w hw l, Nat.testBit_shiftLeft]
    by_cases e : v = i
    · subst e; simp
    · have : (decide (10*v+w ≥ 10*i) && (open1 roots i).testBit (10*v+w-10*i)) = false := by
        by_cases g : 10*v+w ≥ 10*i
        · have : (open1 roots i).testBit (10*v+w-10*i) = false := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (open1_lt roots i) (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [this]
        · simp [g]
      rw [this]; simp [e]

theorem edge_form : ∀ e ∈ EFLOuter.gen [] 10 2 1023, ∀ v < 10, e.testBit v = true →
    ∃ w < 10, w ≠ v ∧ e = 2^v + 2^w ∧ e = 2^v ^^^ 2^w ∧ e.testBit w = true := by decide +kernel

theorem gr_keep (T q : Nat) : ∀ k m p t y, y ∈ t → y ∈ gr T q k m p t := by
  induction q with
  | zero =>
    intro k m p t y h
    cases k with
    | zero => exact List.mem_cons_of_mem _ h
    | succ k => exact h
  | succ q ih =>
    intro k m p t y h
    cases k with
    | zero => exact List.mem_cons_of_mem _ h
    | succ k =>
      change y ∈ (force m fun m => force (piv m) fun v => force (Nat.pow 2 v) fun b => force (Nat.xor m b) fun m' =>
        (Bool.rec (motive := fun _ => List (List Nat) → List (List Nat)) (fun t => t) (fun t => gr T q (Nat.succ k) m' p t) (Nat.ble (Nat.succ k) q)
          (Bool.rec (loop (fun w t => gr T q k (Nat.xor m' (Nat.pow 2 w)) (fun l => p (Nat.add b (Nat.pow 2 w) :: l)) t) 10
            (Nat.land (Nat.land m (Nat.shiftRight T (Nat.mul 10 v))) 1023) t) t (Nat.beq (Nat.land m b) 0)) : List (List Nat)))
      simp only [force_eq]
      have inner : y ∈ (Bool.rec (loop (fun w t => gr T q k (Nat.xor (Nat.xor m (Nat.pow 2 (piv m))) (Nat.pow 2 w)) (fun l => p (Nat.add (Nat.pow 2 (piv m)) (Nat.pow 2 w) :: l)) t) 10
            (Nat.land (Nat.land m (Nat.shiftRight T (Nat.mul 10 (piv m)))) 1023) t) t (Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0) : List (List Nat)) := by
        cases Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0 with
        | true => exact h
        | false => exact loop_keep (fun t => y ∈ t) (fun _ _ => ih _ _ _ _ _) _ _ _ h
      cases Nat.ble (Nat.succ k) q with
      | false => exact inner
      | true => exact ih _ _ _ _ _ inner

theorem gr_mem (roots : List Nat) (q : Nat) : ∀ k m p t r, r ∈ Pool.grow roots q k m → p r ∈ gr (nbr roots) q k m p t := by
  induction q with
  | zero =>
    intro k m p t r h
    cases k with
    | zero => rw [Pool.grow, List.mem_singleton] at h; subst h; exact List.mem_cons_self
    | succ k => rw [Pool.grow] at h; cases h
  | succ q ih =>
    intro k m p t r h
    cases k with
    | zero => rw [Pool.grow, List.mem_singleton] at h; subst h; exact List.mem_cons_self
    | succ k =>
      change p r ∈ (force m fun m => force (piv m) fun v => force (Nat.pow 2 v) fun b => force (Nat.xor m b) fun m' =>
        (Bool.rec (motive := fun _ => List (List Nat) → List (List Nat)) (fun t => t) (fun t => gr (nbr roots) q (Nat.succ k) m' p t) (Nat.ble (Nat.succ k) q)
          (Bool.rec (loop (fun w t => gr (nbr roots) q k (Nat.xor m' (Nat.pow 2 w)) (fun l => p (Nat.add b (Nat.pow 2 w) :: l)) t) 10
            (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 v))) 1023) t) t (Nat.beq (Nat.land m b) 0)) : List (List Nat)))
      simp only [force_eq]
      rw [Pool.grow, List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i lt
          have : Nat.ble (Nat.succ k) q = true := Nat.ble_eq_true_of_le lt
          rw [this]
          rw [piv_eq, Nat.shiftLeft_eq, Nat.one_mul] at h
          exact ih _ _ _ _ _ h
        · cases h
      · obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp h
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        obtain ⟨hc, hm⟩ := List.mem_filter.mp he
        obtain ⟨hg, hb⟩ := List.mem_filter.mp hc
        rw [Bool.and_eq_true] at hb
        obtain ⟨hv, ha⟩ := hb
        have hm : e &&& m = e := by simpa using hm
        have v10 : pivot m < 10 := by
          by_contra no
          have small : ∀ e ∈ EFLOuter.gen [] 10 2 1023, e < 2^10 := by decide +kernel
          have : e.testBit (pivot m) = false := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (small e hg) (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [this] at hv; cases hv
        obtain ⟨w, hw, ne, es, ex, wb⟩ := edge_form e hg _ v10 hv
        have inm (i : Nat) (hi : e.testBit i = true) : m.testBit i = true := by
          rw [← hm, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
        rw [piv_eq] at hv v10 ne es ex
        have tb : (Nat.land (Nat.land m (Nat.shiftRight (nbr roots) (Nat.mul 10 (piv m)))) 1023).testBit w = true := by
          change ((m &&& (nbr roots >>> (10 * piv m))) &&& 1023).testBit w = true
          rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, inm w wb, show (1023:Nat) = 2^10-1 from rfl,
            Nat.testBit_two_pow_sub_one]
          have := nbr_bit roots (piv m) w hw [0,1,2,3,4,5,6,7,8,9]
          have mem : piv m ∈ [0,1,2,3,4,5,6,7,8,9] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          change (nbr roots).testBit _ = _ at this
          rw [this, decide_eq_true mem, decide_eq_true hw, Bool.true_and, Bool.true_and, Bool.and_true]
          change ((1023 - 2^(piv m)) &&& (1023 ^^^ (1023 &&& near (piv m) roots))).testBit w = true
          have far : (near (piv m) roots).testBit w = false := by
            by_contra no
            obtain ⟨r, hr, a, b⟩ := near_bit _ _ roots (by simpa using no)
            have all := List.all_eq_true.mp ha r hr
            have : e &&& r = e := by
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and]
              cases ei : e.testBit i with
              | false => rfl
              | true =>
                rw [ex, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow] at ei
                by_cases i1 : piv m = i
                · rw [← i1, a]; rfl
                · by_cases i2 : w = i
                  · rw [← i2, b]; rfl
                  · simp [i1, i2] at ei
            simp [this] at all
          have pw : ∀ v < 10, ∀ w < 10, w ≠ v → (1023 - 2^v).testBit w = true := by decide +kernel
          rw [Nat.testBit_and, pw _ v10 w hw ne, Nat.testBit_xor, Nat.testBit_and, far, Bool.and_false, Bool.xor_false,
            show (1023:Nat) = 2^10-1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true hw]; rfl
        have nz : Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0 = false := by
          have b : (m &&& 2^(piv m)).testBit (piv m) = true := by
            rw [Nat.testBit_and, Nat.testBit_two_pow_self, inm _ hv]; rfl
          cases z : Nat.beq (Nat.land m (Nat.pow 2 (piv m))) 0 with
          | false => rfl
          | true =>
            have z : m &&& 2^(piv m) = 0 := Nat.eq_of_beq_eq_true z
            rw [z] at b; simp at b
        have inner := loop_hit (fun t => p (e :: r') ∈ t)
          (g := fun w t => gr (nbr roots) q k (Nat.xor (Nat.xor m (Nat.pow 2 (piv m))) (Nat.pow 2 w)) (fun l => p (Nat.add (Nat.pow 2 (piv m)) (Nat.pow 2 w) :: l)) t)
          (fun _ _ => gr_keep _ _ _ _ _ _ _) (j := w) (fun t => by
            have := ih k (m ^^^ e) (fun l => p (e :: l)) t r' hr'
            rw [ex] at this
            have x : (m ^^^ (2^(piv m) ^^^ 2^w)) = Nat.xor (Nat.xor m (Nat.pow 2 (piv m))) (Nat.pow 2 w) := (Nat.xor_assoc ..).symm
            rw [x, ← ex, es] at this
            rw [es]; exact this) 10 _ t (Nat.lt_of_le_of_lt (Nat.and_le_right : _ &&& 1023 ≤ _) (by decide)) tb
        rw [nz]
        cases Nat.ble (Nat.succ k) q with
        | false => exact inner
        | true => exact gr_keep _ _ _ _ _ _ _ inner

theorem rows_mem (roots : List Nat) (x : Nat) : ∀ r ∈ rowMasks roots x, r ∈ rows roots x := by
  intro r h
  change r ∈ force (nbr roots) fun T => gr T (Nat.sub 10 x) x 1023 (fun l => l) []
  rw [force_eq]
  exact gr_mem roots _ _ _ (fun l => l) [] r h
end EFL13M33Three.QuadNine.Walk10.Few

namespace EFL13M33Three.QuadNine.Walk10.Few
/-- alle paren van rijen, in één tabel -/
noncomputable def together (D : Stripe3.Board) (roots : Rep) (b c : Nat) : Bool :=
  pairAll D (Nat.succ (Nat.log2 (Nat.add (rows roots b).length (rows roots c).length))) (rows roots b) (rows roots c)
theorem togetherOK {D : Stripe3.Board} {roots : Rep} {b c : Nat} (ok : together D roots b c = true) :
    ∀ r ∈ rowMasks roots b, ∀ s ∈ rowMasks roots c, hits D r s :=
  fun r hr s hs => pairAllOK ok r (rows_mem _ _ r hr) s (rows_mem _ _ s hs)
end EFL13M33Three.QuadNine.Walk10.Few

