module
public import EFL13.M33Three.ReciprocalQuickBase
public import EFL13.M33Three.ReciprocalPairTable
public import EFL13.M33Three.ReciprocalTwoBatchSlimCheck
/-!
# Alle rijen in één getal

Functies die per bit werken (`tripleScan`, `slimBits`, `options`) geven op één getal met alle rijen naast
elkaar in elke strook dezelfde uitkomst als op de losse rij.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few.Quick
open EFLLanes EFLQuick EFL13Geometry Finset Outside Batch
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Alle rijen in één getal -/
/-- `g r` voor elke rij, in stroken van `W` bits -/
noncomputable def vec {Y : Type} (W : ℕ) (g : Y → ℕ) (R : List Y) : ℕ := whole W (fun r => cut W (g r)) 10 R fun x => x
theorem vec_bit {Y : Type} {W : ℕ} (g : Y → ℕ) {R : List Y} {j q : ℕ} (hj : j < R.length) (hq : q < W) :
    (vec W g R).testBit (W*j+q) = (g R[j]).testBit q := by
  rw [vec, whole_eq, pk_testBit _ R (fun _ _ => cut_lt W _) j hq, List.getElem?_eq_getElem hj]
  change (g R[j] &&& (2^W-1)).testBit q = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hq, Bool.and_true]
/-- dezelfde waarde in elke strook -/
theorem copy_bit {W n c j q : ℕ} (hc : c < 2^W) (hj : j < n) (hq : q < W) :
    (Nat.mul (pk W (fun _ => 1) (List.range n)) c).testBit (W*j+q) = c.testBit q := by
  have : Nat.mul (pk W (fun _ => 1) (List.range n)) c = pk W (fun _ => c) (List.range n) :=
    (pk_mul _ _ _).trans (pk_congr fun _ _ => Nat.one_mul _)
  rw [this, pk_testBit _ _ (fun _ _ => hc) j hq, List.getElem?_range hj]; rfl

theorem scan_bits {f g : ℕ → ℕ} {a b : ℕ} (m : ℕ) (eq : ∀ t < m, (f t).testBit a = (g t).testBit b) :
    (tripleScan f m).1.testBit a = (tripleScan g m).1.testBit b ∧
    (tripleScan f m).2.1.testBit a = (tripleScan g m).2.1.testBit b ∧
    (tripleScan f m).2.2.testBit a = (tripleScan g m).2.2.testBit b := by
  induction m with
  | zero => simp [tripleScan]
  | succ m ih =>
    have i := ih fun t ht => eq t (by omega)
    simp only [tripleScan, Nat.testBit_or, Nat.testBit_and, eq m (by omega), i.1, i.2.1, i.2.2, and_self]

/-- plaats `p+q` van `F` leest hetzelfde als plaats `q` van `f`, voor negen tinten van `w` bits -/
def Reads (w p : ℕ) (F f : ℕ) : Prop := ∀ q < 9*w, F.testBit (p+q) = f.testBit q
theorem Reads.shade {w p F f : ℕ} (h : Reads w p F f) {i k : ℕ} (hi : i < 9) (hk : k < w) :
    (F >>> (w*i)).testBit (p+k) = (f >>> (w*i)).testBit k := by
  have := Nat.mul_le_mul_left w (show i+1 ≤ 9 by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w 9] at this
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, show w*i+(p+k) = p+(w*i+k) by omega]
  exact h _ (by omega)
theorem Reads.scan {w p : ℕ} {F f : ℕ → ℕ} {m : ℕ} (h : ∀ x < m, Reads w p (F x) (f x)) :
    Reads w p (tripleScan F m).1 (tripleScan f m).1 ∧ Reads w p (tripleScan F m).2.1 (tripleScan f m).2.1 :=
  ⟨fun q hq => (scan_bits m fun x hx => h x hx q hq).1, fun q hq => (scan_bits m fun x hx => h x hx q hq).2.1⟩

theorem slim_bits {w p k : ℕ} {F f : ℕ → ℕ} (h : ∀ x < 10, Reads w p (F x) (f x)) (hk : k < w) :
    (slimBits w F).testBit (p+k) = (slimBits w f).testBit k := by
  unfold slimBits slimScan
  have s := Reads.scan h
  have away (x : ℕ) (hx : x < 10) : Reads w p (slimAway F (tripleScan F 10) x) (slimAway f (tripleScan f 10) x) := by
    intro q hq
    simp only [slimAway, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, s.1 q hq, s.2 q hq, h x hx q hq]
  have fold : ∀ l : List ℕ, (∀ x ∈ l, x < 10) →
      (l.foldr (fun x z => (tripleScan (fun i => slimAway F (tripleScan F 10) x >>> (w*i)) 9).2.1 &&& z)
        (tripleScan (fun i => (tripleScan F 10).1 >>> (w*i)) 9).2.2).testBit (p+k) =
      (l.foldr (fun x z => (tripleScan (fun i => slimAway f (tripleScan f 10) x >>> (w*i)) 9).2.1 &&& z)
        (tripleScan (fun i => (tripleScan f 10).1 >>> (w*i)) 9).2.2).testBit k := by
    intro l
    induction l with
    | nil => intro _; exact (scan_bits 9 fun i hi => s.1.shade hi hk).2.2
    | cons x l ih =>
      intro hl
      rw [List.foldr_cons, List.foldr_cons, Nat.testBit_and, Nat.testBit_and, ih fun y hy => hl y (by simp [hy]),
        (scan_bits 9 fun i hi => (away x (hl x (by simp))).shade hi hk).2.1]
  exact fold _ fun x hx => List.mem_range.mp hx

/-! ## Dezelfde functies met uitgerekende tussengetallen -/
noncomputable def tscan {α : Type} (l : List ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → α) → α :=
  List.rec (fun a b c k => k a b c) (fun x _ r a b c k => force x fun x =>
    force (Nat.lor c (Nat.land b x)) fun c => force (Nat.lor b (Nat.land a x)) fun b => force (Nat.lor a x) fun a => r a b c k) l
theorem tscan_cons {α : Type} (x : ℕ) (l : List ℕ) (a b c : ℕ) (k : ℕ → ℕ → ℕ → α) :
    tscan (x :: l) a b c k = tscan l (a ||| x) (b ||| (a &&& x)) (c ||| (b &&& x)) k := by
  change force x (fun x => force (Nat.lor c (Nat.land b x)) fun c => force (Nat.lor b (Nat.land a x)) fun b => force (Nat.lor a x) fun a =>
    tscan l a b c k) = _
  simp only [force_eq]; rfl
theorem tscan_app {α : Type} (x : ℕ) : ∀ (l : List ℕ) (a b c : ℕ) (k : ℕ → ℕ → ℕ → α), tscan (l ++ [x]) a b c k =
    tscan l a b c fun a b c => k (a ||| x) (b ||| (a &&& x)) (c ||| (b &&& x))
  | [], a, b, c, k => by rw [List.nil_append, tscan_cons]; rfl
  | y :: l, a, b, c, k => by rw [List.cons_append, tscan_cons, tscan_cons, tscan_app x l]
theorem tscan_eq {α : Type} (f : ℕ → ℕ) (m : ℕ) (k : ℕ → ℕ → ℕ → α) :
    tscan ((List.range m).map f) 0 0 0 k = k (tripleScan f m).1 (tripleScan f m).2.1 (tripleScan f m).2.2 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, tscan_app, ih]; rfl
noncomputable def shifts (w n m : ℕ) : List ℕ := (List.range n).map fun i => Nat.shiftRight m (Nat.mul w i)
theorem tscan_shifts {α : Type} (w n m : ℕ) (k : ℕ → ℕ → ℕ → α) :
    tscan (shifts w n m) 0 0 0 k = k (tripleScan (fun i => m >>> (w*i)) n).1 (tripleScan (fun i => m >>> (w*i)) n).2.1 (tripleScan (fun i => m >>> (w*i)) n).2.2 :=
  tscan_eq (fun i => m >>> (w*i)) n k
noncomputable def slimQ (w : ℕ) (Fs : List ℕ) : ℕ :=
  tscan Fs 0 0 0 fun a b _ => List.rec (tscan (shifts w 9 a) 0 0 0 fun _ _ c => c)
    (fun x _ z => force z fun z => force (Nat.lor (Nat.xor a (Nat.land a x)) b) fun y => tscan (shifts w 9 y) 0 0 0 fun _ b _ => Nat.land b z) Fs
theorem slim_fold (w a b : ℕ) (F : ℕ → ℕ) : ∀ l : List ℕ,
    (List.rec (tscan (shifts w 9 a) 0 0 0 fun _ _ c => c)
      (fun x _ z => force z fun z => force (Nat.lor (Nat.xor a (Nat.land a x)) b) fun y => tscan (shifts w 9 y) 0 0 0 fun _ b _ => Nat.land b z) (l.map F) : ℕ) =
    l.foldr (fun x z => (slimScan w ((a ^^^ (a &&& F x)) ||| b)).2.1 &&& z) (slimScan w a).2.2
  | [] => tscan_shifts w 9 a _
  | x :: l => by
    rw [List.foldr_cons, ← slim_fold w a b F l, List.map_cons]
    change force _ (fun z => force _ fun y => tscan (shifts w 9 y) 0 0 0 fun _ b _ => Nat.land b z) = _
    rw [force_eq, force_eq, tscan_shifts]; rfl
theorem slimQ_eq (w : ℕ) (F : ℕ → ℕ) : slimQ w ((List.range 10).map F) = slimBits w F := by
  rw [slimQ, tscan_eq, slim_fold]; rfl

/-! ## De getallen per rij, allemaal tegelijk -/
variable (D : Stripe3.Board) (roots : Rep)
/-- opties op punt `x` voor alle rijen: `P` is de rij gepakte woorden, `o` de rij enen -/
noncomputable def optV (W o P : ℕ) (R : List Rep) (x : ℕ) : ℕ :=
  force (Nat.mul o (Nat.sub (Nat.pow 2 W) 1)) fun A =>
  Nat.land (vec W (fun r => Bool.rec (Nat.sub (Nat.pow 2 W) 1) 0 (any (fun m => Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1) r)) R)
    (Nat.xor A (Nat.land A (Nat.lor P (Nat.mul o (cut W (Stripe3.pack D ((edges roots).filter fun m => m.testBit x)))))))

theorem bit_one (m x : ℕ) : Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1 = m.testBit x := by
  change Nat.beq ((m >>> x) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2^x) with h | h <;> rw [h] <;> rfl

theorem opt_reads {R : List Rep} {j : ℕ} (hj : j < R.length) (x : ℕ) :
    Reads D.w (D.w*9*j) (optV D roots (D.w*9) (pk (D.w*9) (fun _ => 1) (List.range R.length)) (vec (D.w*9) (Stripe3.pack D) R) R x)
      (options D roots R[j] x) := by
  intro q hq
  have hq : q < D.w*9 := by omega
  rw [optV, force_eq]
  change Nat.testBit (_ &&& (_ ^^^ (_ &&& (_ ||| _)))) _ = _
  have c1 : (Nat.mul (pk (D.w*9) (fun _ => 1) (List.range R.length)) (Nat.sub (Nat.pow 2 (D.w*9)) 1)).testBit (D.w*9*j+q) =
      (2^(D.w*9)-1).testBit q := copy_bit (full_lt _) hj hq
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, vec_bit _ hj hq, vec_bit _ hj hq,
    c1, copy_bit (cut_lt _ _) hj hq]
  have ea : any (fun m => Nat.beq (Nat.land (Nat.shiftRight m x) 1) 1) R[j] = R[j].any (fun m => m.testBit x) := by
    rw [Bool.eq_iff_iff, any_iff, List.any_eq_true]
    simp only [bit_one]
  have ec : (cut (D.w*9) (Stripe3.pack D ((edges roots).filter fun m => m.testBit x))).testBit q =
      (Stripe3.pack D ((edges roots).filter fun m => m.testBit x)).testBit q := by
    change (_ &&& (2^(D.w*9)-1)).testBit q = _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hq, Bool.and_true]
  rw [ea, ec]
  unfold options
  cases R[j].any (fun m => m.testBit x) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
    change ((2^(D.w*9)-1).testBit q && _) = _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hq, Bool.true_and]

noncomputable def slimV (W o P : ℕ) (R : List Rep) : ℕ := mapF (optV D roots W o P R) (List.range 10) (slimQ D.w)
theorem slim_row {R : List Rep} {j k : ℕ} (hj : j < R.length) (hk : k < D.w) :
    (slimV D roots (D.w*9) (pk (D.w*9) (fun _ => 1) (List.range R.length)) (vec (D.w*9) (Stripe3.pack D) R) R).testBit (D.w*9*j+k) =
      (slimBits D.w (options D roots R[j])).testBit k := by
  rw [slimV, mapF_eq, slimQ_eq]
  exact slim_bits (fun x _ => opt_reads D roots hj x) hk

theorem get_row {R : List Rep} {r : Rep} (h : r ∈ R) : ∃ j, ∃ hj : j < R.length, R[j] = r := List.getElem_of_mem h

end EFL13M33Three.QuadNine.Walk10.Few.Quick
