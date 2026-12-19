module
public import EFL13.M33Three.FourRow
public import EFL13.LaneWords
/-!
# Snelle versie van `FourSpare.row`

Een toets vervangt de drie voorwaarden van `FourSpare.row`. Per kleur staat bij elk punt welke lijn het bevat,
zodat een extra lijn in een bewerking wordt beoordeeld.
-/
@[expose] public section
/-! Snelle versie van `FourSpare.row`: per kleur staat bij elk punt de lijn die het bevat. -/
namespace EFL13M33Three.FourSpare.Quick
open EFLLanes EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette TwoSpare Finset

theorem both {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by cases b <;> simp_all
theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases e : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h
noncomputable def loop {α : Type} (g : Nat → α → α) (f : Nat) : Nat → α → α :=
  Nat.rec (fun _ t => t) (fun _ r s t => force s fun s =>
    Bool.rec (force (Nat.log2 s) fun h => r (Nat.sub s (Nat.pow 2 h)) (g h t)) t (Nat.beq s 0)) f
def bits (f s : Nat) : List Nat := (List.range f).filter s.testBit
theorem bits_succ (f s : Nat) : bits (f+1) s = bits f s ++ if s.testBit f = true then [f] else [] := by
  rw [bits, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]; rfl
theorem bits_up {h s : Nat} (hs : s < 2^h) : ∀ N, h ≤ N → bits N s = bits h s := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [bits_succ, ih, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hN))]; simp
theorem bits_congr {f s t : Nat} (h : ∀ j, j < f → s.testBit j = t.testBit j) : bits f s = bits f t :=
  List.filter_congr fun j hj => h j (List.mem_range.mp hj)

theorem loop_eq {α : Type} (g : Nat → α → α) : ∀ f s t, s < 2^f → loop g f s t = (bits f s).foldr g t := by
  intro f
  induction f with
  | zero => intro s t _; rfl
  | succ f ih =>
    intro s t hs
    change (force s fun s => (Bool.rec (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t)) t (Nat.beq s 0) : α)) = _
    rw [force_eq]
    rcases Nat.eq_zero_or_pos s with rfl | pos
    · rw [bits_up (h := 0) (by decide) (f+1) (by omega)]; rfl
    have : Nat.beq s 0 = false := by cases s with | zero => omega | succ s => rfl
    rw [this]
    change (force (Nat.log2 s) fun h => loop g f (Nat.sub s (Nat.pow 2 h)) (g h t)) = _
    rw [force_eq]
    let h := Nat.log2 s
    have lo : 2^h ≤ s := Nat.log2_self_le (by omega)
    have hi : s < 2^(h+1) := Nat.lt_log2_self
    have hf : h ≤ f := by
      by_contra no
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show f+1 ≤ h by omega)
      omega
    have small : s - 2^h < 2^h := by rw [Nat.pow_succ] at hi; omega
    have e : s = 2^h * 1 + (s - 2^h) := by omega
    have bit : s.testBit h = true := by rw [e, Nat.testBit_two_pow_mul_add _ small]; simp
    have same : ∀ j, j < h → (s - 2^h).testBit j = s.testBit j := by
      intro j hj; conv_rhs => rw [e, Nat.testBit_two_pow_mul_add _ small]
      simp [hj]
    change loop g f (s - 2^h) (g h t) = _
    rw [ih _ _ (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) hf)), bits_up hi (f+1) (by omega), bits_succ, bit,
      bits_up small f hf, bits_congr same]
    simp

/-- bij elk punt `x` van `u` het woord `w`, dertien bits per punt -/
noncomputable def at' (u w : Nat) : Nat := loop (fun x a => Nat.lor a (Nat.shiftLeft w (Nat.mul 13 x))) 13 (Nat.land u 8191) 0
theorem at_bit {u w x y : Nat} (hx : x < 13) (a : u.testBit x = true) (b : w.testBit y = true) : (at' u w).testBit (13*x+y) = true := by
  have lt : Nat.land u 8191 < 2^13 := Nat.lt_of_le_of_lt (Nat.and_le_right : _ ≤ 8191) (by decide)
  rw [at', loop_eq _ _ _ _ lt]
  have m : x ∈ bits 13 (Nat.land u 8191) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hx, ?_⟩
    change (u &&& 8191).testBit x = true
    rw [Nat.testBit_and, a, show (8191:Nat) = 2^13-1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hx
  revert m
  generalize bits 13 (Nat.land u 8191) = l
  intro m
  induction l with
  | nil => simp at m
  | cons z l ih =>
    rw [List.foldr_cons]
    change (_ ||| (w <<< (13*z))).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp m with rfl | m
    · right; rw [Nat.testBit_shiftLeft]; simp [b]
    · left; exact ih m

theorem line_bit {m : Nat} {x : Fin 13} : x ∈ line m ↔ m.testBit x.val = true := mem_line
/-- minstens twee punten -/
noncomputable def two (m : Nat) : Bool :=
  Bool.rec false (Bool.rec (Bool.rec true false (Nat.beq m (Nat.pow 2 (Nat.log2 m)))) false (Nat.beq m 0)) (Nat.ble m 8191)
theorem two_ok {m : Nat} (h : two m = true) : m < 8192 ∧ 2 ≤ (line m).card := by
  obtain ⟨a, h⟩ := both h
  have lt : m < 8192 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true a)
  rw [beq_dec, beq_dec] at h
  have nz : m ≠ 0 := by rintro rfl; simp at h
  rw [decide_eq_false nz] at h
  have np : m ≠ 2^(Nat.log2 m) := fun e => by
    have : decide (m = Nat.pow 2 (Nat.log2 m)) = true := decide_eq_true e
    rw [this] at h; cases h
  refine ⟨lt, ?_⟩
  have lo : 2^(Nat.log2 m) ≤ m := Nat.log2_self_le nz
  have hi : m < 2^(Nat.log2 m + 1) := Nat.lt_log2_self
  have low (x : Nat) (b : m.testBit x = true) : x < 13 := by
    by_contra g
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2^13 from lt) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp g)))] at b; cases b
  have small : m - 2^(Nat.log2 m) < 2^(Nat.log2 m) := by rw [Nat.pow_succ] at hi; omega
  have e : m = 2^(Nat.log2 m) * 1 + (m - 2^(Nat.log2 m)) := by omega
  have top : m.testBit (Nat.log2 m) = true := by
    have := Nat.testBit_two_pow_mul_add 1 small (Nat.log2 m)
    rw [← e] at this; rw [this]; simp
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (show m - 2^(Nat.log2 m) ≠ 0 by omega)
  have jl : j < Nat.log2 m := by
    by_contra g
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp g)))] at hj; cases hj
  have bj : m.testBit j = true := by
    have := Nat.testBit_two_pow_mul_add 1 small j
    rw [← e] at this; rw [this]; simp [jl, hj]
  exact one_lt_card.mpr ⟨⟨_, low _ top⟩, line_bit.mpr top, ⟨j, low j bj⟩, line_bit.mpr bj, fun h => by
    have := congrArg Fin.val h; simp only at this; omega⟩

/-! Een boekje: kleuren aflezen, toetsen en de bezetting bijhouden. -/
noncomputable def pass (V : List Nat) (K : Nat → Bool) : Nat → Nat → Bool :=
  List.rec (fun _ A => K A) (fun v _ r k A => force (Nat.shiftLeft v (Nat.mul 169 (Nat.mod k 11))) fun s =>
    Bool.rec false (force (Nat.div k 11) fun k => force (Nat.lor A s) fun A => r k A) (Nat.beq (Nat.land s A) 0)) V
def Has (A : Nat) (L : List Entry) : Prop := ∀ e ∈ L, ∀ x < 13, ∀ y < 13, e.1.testBit x = true → e.1.testBit y = true →
  A.testBit (169*e.2.val + (13*x+y)) = true
def From (u : Nat) (L : List Entry) : Prop := ∀ p, u.testBit p = true → ∃ e ∈ L, ∃ x < 13, p = 13*e.2.val + x ∧ e.1.testBit x = true
theorem pass_ok {K : Nat → Bool} : ∀ (ms : List Nat) (k A : Nat) (L : List Entry) (u : Nat), (∀ m ∈ ms, m < 8192) → Has A L → From u L →
    pass (ms.map fun m => at' m m) K k A = true → scan u (paint ms k) = true ∧ ∃ A', K A' = true ∧ Has A' (L ++ paint ms k)
  | [], k, A, L, u, _, hA, _, h => ⟨rfl, A, h, by simpa [paint] using hA⟩
  | m :: ms, k, A, L, u, hm, hA, hu, h => by
    change (force (Nat.shiftLeft (at' m m) (Nat.mul 169 (Nat.mod k 11))) fun s => (Bool.rec false (force (Nat.div k 11) fun k => force (Nat.lor A s) fun A =>
      pass (ms.map fun m => at' m m) K k A) (Nat.beq (Nat.land s A) 0) : Bool)) = true at h
    simp only [force_eq] at h
    obtain ⟨z, h⟩ := both h
    have z : (at' m m <<< (169*(k%11))) &&& A = 0 := Nat.eq_of_beq_eq_true z
    let e : Entry := (m, Fin.ofNat 13 (k%11))
    have ev : e.2.val = k%11 := by change (k%11)%13 = _; omega
    have stamp (x y : Nat) (hx : x < 13) (hy : y < 13) (a : m.testBit x = true) (b : m.testBit y = true) :
        (at' m m <<< (169*(k%11))).testBit (169*(k%11) + (13*x+y)) = true := by
      rw [Nat.testBit_shiftLeft]; simp [at_bit hx a b]
    have lt := hm m (by simp)
    have low (x : Nat) (b : m.testBit x = true) : x < 13 := by
      by_contra g
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2^13 from lt) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp g)))] at b; cases b
    have clean : slot e &&& u = 0 := by
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra no
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (by simpa using no : ((slot e).testBit p && u.testBit p) = true)
      obtain ⟨f, hf, x, hx, rfl, fx⟩ := hu p b
      have a : (m <<< (13*e.2.val)).testBit (13*f.2.val+x) = true := a
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at a
      have y := low _ a.2
      have ce : f.2.val = e.2.val := by omega
      have mx : m.testBit x = true := by
        have := a.2; rwa [ce, Nat.add_sub_cancel_left] at this
      have t1 := hA f hf x hx x hx fx fx
      rw [ce, ev] at t1
      have := congrArg (·.testBit (169*(k%11) + (13*x+x))) z
      simp only [Nat.testBit_and, stamp x x hx hx mx mx, t1, Nat.zero_testBit] at this
      cases this
    have hA' : Has (A ||| (at' m m <<< (169*(k%11)))) (L ++ [e]) := by
      intro f hf x hx y hy a b
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_append.mp hf with hf | hf
      · exact .inl (hA f hf x hx y hy a b)
      · obtain rfl := List.mem_singleton.mp hf
        right; rw [ev]; exact stamp x y hx hy a b
    have hu' : From (u ||| slot e) (L ++ [e]) := by
      intro p h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨f, hf, r⟩ := hu p h; exact ⟨f, by simp [hf], r⟩
      · have h : (m <<< (13*e.2.val)).testBit p = true := h
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨e, by simp, p - 13*e.2.val, low _ h.2, by omega, h.2⟩
    obtain ⟨s, A', g1, g2⟩ := pass_ok ms (k/11) _ (L ++ [e]) (u ||| slot e) (fun x hx => hm x (by simp [hx])) hA' hu' h
    refine ⟨?_, A', g1, ?_⟩
    · rw [paint, scan, Bool.and_eq_true]
      exact ⟨beq_iff_eq.mpr clean, s⟩
    · have q : L ++ [e] ++ paint ms (k/11) = L ++ paint (m :: ms) k := by rw [List.append_assoc]; rfl
      rw [← q]; exact g2

noncomputable def extra (A : Nat) (l : List Entry) : Bool :=
  List.rec true (fun e _ r => Bool.rec false r (force e.2.val fun k => Bool.rec false
    (Nat.beq (Nat.land A (Nat.shiftLeft (at' e.1 (Nat.xor 8191 (Nat.land 8191 e.1))) (Nat.mul 169 k))) 0) (Nat.blt k 11))) l
theorem extra_ok {A : Nat} {L : List Entry} (hA : Has A L) (small : ∀ e ∈ L, e.1 < 8192) : ∀ l : List Entry, extra A l = true →
    l.all (fun e => decide (e.2.val < 11) && allowed L e.1 e.2) = true
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨a, h⟩ := both h
    rw [force_eq] at a
    obtain ⟨b, a⟩ := both a
    have a : A &&& (at' e.1 (8191 ^^^ (8191 &&& e.1)) <<< (169*e.2.val)) = 0 := Nat.eq_of_beq_eq_true a
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (by simpa [Nat.blt_eq] using b), List.all_eq_true.mpr fun r hr => ?_⟩, extra_ok hA small l h⟩
    by_cases c : r.2 = e.2
    · have low (x : Nat) (b : r.1.testBit x = true) : x < 13 := by
        by_contra g
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show r.1 < 2^13 from small r hr) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp g)))] at b; cases b
      by_cases d : r.1 &&& e.1 = 0
      · simp [d]
      · obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero d
        rw [Nat.testBit_and, Bool.and_eq_true] at hx
        have sub : r.1 &&& e.1 = r.1 := by
          apply Nat.eq_of_testBit_eq; intro y
          rw [Nat.testBit_and]
          cases ry : r.1.testBit y with
          | false => rfl
          | true =>
            cases ey : e.1.testBit y with
            | true => rfl
            | false =>
              have hy := low y ry
              have t1 := hA r hr x (low x hx.1) y hy hx.1 ry
              have w : (8191 ^^^ (8191 &&& e.1)).testBit y = true := by
                rw [Nat.testBit_xor, Nat.testBit_and, ey, show (8191:Nat) = 2^13-1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hy]
              have t2 : (at' e.1 (8191 ^^^ (8191 &&& e.1)) <<< (169*e.2.val)).testBit (169*r.2.val + (13*x+y)) = true := by
                rw [c, Nat.testBit_shiftLeft]; simp [at_bit (low x hx.1) hx.2 w]
              have := congrArg (·.testBit (169*r.2.val + (13*x+y))) a
              simp only [Nat.testBit_and, t1, t2, Nat.zero_testBit] at this
              cases this
        simp [sub]
    · simp [c]

noncomputable def books (V : List Nat) (rs : List Ticket) : Bool :=
  List.rec true (fun t _ r => Bool.rec false r (pass V (fun A => extra A t.2) t.1 0)) rs
theorem books_ok {ms : List Nat} (hm : ∀ m ∈ ms, m < 8192) : ∀ rs : List Ticket, books (ms.map fun m => at' m m) rs = true → rs.all (good ms) = true
  | [], _ => rfl
  | t :: rs, h => by
    obtain ⟨a, h⟩ := both h
    obtain ⟨s, A, e, hA⟩ := pass_ok ms t.1 0 [] 0 hm (by simp [Has]) (by intro p h; simp at h) a
    rw [List.all_cons, Bool.and_eq_true, good, Bool.and_eq_true]
    refine ⟨⟨s, extra_ok (by simpa using hA) (fun f hf => ?_) _ e⟩, books_ok hm rs h⟩
    have := List.mem_map_of_mem (f := Prod.fst) hf
    rw [masks] at this; exact hm _ this

/-! Het aanvullen van de kern met losse paren, de maten en de dekking. -/
def pairN : List Nat := [3, 5, 9, 17, 33, 65, 129, 257, 513, 1025, 2049, 4097, 6, 10, 18, 34, 66, 130, 258, 514, 1026, 2050, 4098, 12, 20, 36, 68, 132, 260, 516, 1028, 2052, 4100, 24, 40, 72, 136, 264, 520, 1032, 2056, 4104, 48, 80, 144, 272, 528, 1040, 2064, 4112, 96, 160, 288, 544, 1056, 2080, 4128, 192, 320, 576, 1088, 2112, 4160, 384, 640, 1152, 2176, 4224, 768, 1280, 2304, 4352, 1536, 2560, 4608, 3072, 5120, 6144]
theorem pair_eq : MaskCompletion.pairs = pairN := by decide +kernel
noncomputable def fresh (fixed : List Nat) (m : Nat) : Bool := List.rec true (fun l _ r => Bool.rec r false (Nat.beq (Nat.land m l) m)) fixed
theorem fresh_eq (m : Nat) : ∀ fixed, fresh fixed m = fixed.all (fun l => m &&& l != m)
  | [] => rfl
  | l :: ls => by
    change (Bool.rec (fresh ls m) false (Nat.beq (m &&& l) m) : Bool) = _
    rw [fresh_eq m ls, beq_dec, List.all_cons]
    by_cases h : m &&& l = m <;> simp [h]
noncomputable def litL (l : List Nat) (K : List Nat → Bool) : Bool := (List.rec (fun K => K []) (fun m _ r K => force m fun m => r fun t => K (m :: t)) l : (List Nat → Bool) → Bool) K
theorem litL_eq : ∀ (l : List Nat) (K : List Nat → Bool), litL l K = K l
  | [], _ => rfl
  | m :: l, K => by
    change (force m fun m => litL l fun t => K (m :: t)) = _
    rw [force_eq, litL_eq l]
/-- alle lijnen van de aangevulde kern, met hun puntentabel; telkens minstens twee punten -/
noncomputable def fill (fixed : List Nat) (K : List Nat → Bool) : Bool :=
  (List.rec (fun K => (List.rec (fun K => K []) (fun m _ r K => Bool.rec (r K) (Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) (fresh fixed m)) pairN : (List Nat → Bool) → Bool) K)
    (fun m _ r K => Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) fixed : (List Nat → Bool) → Bool) K
theorem fill_pairs (fixed : List Nat) : ∀ (l : List Nat) (K : List Nat → Bool),
    (List.rec (fun K => K []) (fun m _ r K => Bool.rec (r K) (Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) (fresh fixed m)) l : (List Nat → Bool) → Bool) K = true →
      (∀ m ∈ l.filter (fresh fixed), two m = true) ∧ K ((l.filter (fresh fixed)).map fun m => at' m m) = true
  | [], K, h => ⟨by simp, h⟩
  | m :: l, K, h => by
    cases f : fresh fixed m with
    | false =>
      have h : (List.rec (fun K => K []) (fun m _ r K => Bool.rec (r K) (Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) (fresh fixed m)) l : (List Nat → Bool) → Bool) K = true := by
        have : (Bool.rec _ _ (fresh fixed m) : Bool) = true := h
        rw [f] at this; exact this
      rw [List.filter_cons, f]; exact fill_pairs fixed l K h
    | true =>
      have h : (Bool.rec false (force (at' m m) fun v => (List.rec (fun K => K []) (fun m _ r K => Bool.rec (r K) (Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) (fresh fixed m)) l : (List Nat → Bool) → Bool) fun t => K (v :: t)) (two m) : Bool) = true := by
        have : (Bool.rec _ _ (fresh fixed m) : Bool) = true := h
        rw [f] at this; exact this
      obtain ⟨a, b⟩ := both h
      rw [force_eq] at b
      obtain ⟨p, q⟩ := fill_pairs fixed l _ b
      rw [List.filter_cons, f]
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [a, p x hx], q⟩
theorem fill_ok (fixed : List Nat) (K : List Nat → Bool) (h : fill fixed K = true) :
    (∀ m ∈ MaskCompletion.filled fixed, two m = true) ∧ K ((MaskCompletion.filled fixed).map fun m => at' m m) = true := by
  have e : MaskCompletion.filled fixed = fixed ++ pairN.filter (fresh fixed) := by
    rw [MaskCompletion.filled, pair_eq]; congr 1
    exact List.filter_congr fun m _ => (fresh_eq m fixed).symm
  rw [e]
  have gen : ∀ (l : List Nat) (K : List Nat → Bool),
      (List.rec (fun K => (List.rec (fun K => K []) (fun m _ r K => Bool.rec (r K) (Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) (fresh fixed m)) pairN : (List Nat → Bool) → Bool) K)
        (fun m _ r K => Bool.rec false (force (at' m m) fun v => r fun t => K (v :: t)) (two m)) l : (List Nat → Bool) → Bool) K = true →
      (∀ m ∈ l ++ pairN.filter (fresh fixed), two m = true) ∧ K ((l ++ pairN.filter (fresh fixed)).map fun m => at' m m) = true := by
    intro l
    induction l with
    | nil => intro K h; exact fill_pairs fixed pairN K h
    | cons m l ih =>
      intro K h
      obtain ⟨a, b⟩ := both h
      rw [force_eq] at b
      obtain ⟨p, q⟩ := ih _ b
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [a, p x hx], q⟩
  exact gen fixed K h

noncomputable def seen (rs : List Ticket) : Nat :=
  List.rec 0 (fun t _ r => (List.rec r (fun e _ q => Nat.lor q (Nat.pow 2 e.1)) t.2 : Nat)) rs
theorem seen_bit (m : Nat) : ∀ rs : List Ticket, (seen rs).testBit m = true → m ∈ rs.flatMap (fun r => r.2.map Prod.fst)
  | [], h => by rw [show seen [] = 0 from rfl] at h; simp at h
  | t :: rs, h => by
    rw [List.flatMap_cons, List.mem_append]
    have gen : ∀ l : List Entry, ((List.rec (seen rs) (fun e _ q => Nat.lor q (Nat.pow 2 e.1)) l : Nat)).testBit m = true →
        m ∈ l.map Prod.fst ∨ (seen rs).testBit m = true := by
      intro l
      induction l with
      | nil => exact fun h => .inr h
      | cons e l ih =>
        intro h
        have h : ((List.rec (seen rs) (fun e _ q => Nat.lor q (Nat.pow 2 e.1)) l : Nat) ||| 2^e.1).testBit m = true := h
        rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · rcases ih h with h | h
          · left; simp only [List.map_cons, List.mem_cons]; exact .inr h
          · exact .inr h
        · left; rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
          subst h; simp
    rcases gen t.2 h with h | h
    · exact .inl h
    · exact .inr (seen_bit m rs h)
/-- hoogstens `n` lijnen blijven over -/
noncomputable def left' (t S : Nat) (xs : List Nat) : Nat → Bool :=
  List.rec (fun _ => true) (fun m _ r n => Bool.rec
    (Bool.rec (Nat.rec false (fun k _ => r k) n) (r n) (two (Nat.land m t))) (r n) (Nat.beq (Nat.land (Nat.shiftRight S m) 1) 1)) xs
theorem left_ok {t : Nat} {rs : List Ticket} : ∀ (xs : List Nat) (n : Nat), left' t (seen rs) xs n = true →
    ((later t xs).toFinset \ (rs.flatMap (fun r => r.2.map Prod.fst)).toFinset).card ≤ n
  | [], _, _ => by simp [later]
  | m :: xs, n, h => by
    let Z := (rs.flatMap (fun r => r.2.map Prod.fst)).toFinset
    change (Bool.rec (Bool.rec (Nat.rec false (fun k _ => left' t (seen rs) xs k) n) (left' t (seen rs) xs n) (two (Nat.land m t)))
      (left' t (seen rs) xs n) (Nat.beq (Nat.land (Nat.shiftRight (seen rs) m) 1) 1) : Bool) = true at h
    have sub : (later t (m :: xs)).toFinset \ Z ⊆ insert m ((later t xs).toFinset \ Z) := by
      intro x hx
      obtain ⟨a, b⟩ := mem_sdiff.mp hx
      obtain ⟨a, c⟩ := List.mem_filter.mp (List.mem_toFinset.mp a)
      rcases List.mem_cons.mp a with rfl | a
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨a, c⟩), b⟩)
    cases s : Nat.beq (Nat.land (Nat.shiftRight (seen rs) m) 1) 1 with
    | true =>
      rw [s] at h
      have inZ : m ∈ Z := by
        refine List.mem_toFinset.mpr (seen_bit m rs ?_)
        have s : ((seen rs >>> m) &&& 1) = 1 := Nat.eq_of_beq_eq_true s
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at s
        rw [Nat.testBit_eq_decide_div_mod_eq, s]; rfl
      refine le_trans (card_le_card fun x hx => ?_) (left_ok xs n h)
      rcases mem_insert.mp (sub hx) with rfl | g
      · exact absurd inZ (mem_sdiff.mp hx).2
      · exact g
    | false =>
      rw [s] at h
      cases w : two (Nat.land m t) with
      | true =>
        rw [w] at h
        have big := (two_ok w).2
        have e : line (Nat.land m t) = line m ∩ line t := by
          ext x; rw [mem_inter, line_bit, line_bit, line_bit]
          change (m &&& t).testBit _ = true ↔ _
          rw [Nat.testBit_and, Bool.and_eq_true]
        rw [e] at big
        have : later t (m :: xs) = later t xs := by
          unfold later; rw [List.filter_cons]
          have : decide ((line m ∩ line t).card ≤ 1) = false := decide_eq_false (by omega)
          rw [this]; rfl
        rw [this]; exact left_ok xs n h
      | false =>
        rw [w] at h
        cases n with
        | zero => cases h
        | succ n => exact le_trans (card_le_card sub) (le_trans (card_insert_le _ _) (Nat.succ_le_succ (left_ok xs n h)))

noncomputable def test (core xs : List Nat) (t : Nat) (rs : List Ticket) : Bool :=
  Bool.rec false (litL (t :: core) fun fixed => fill fixed fun V => books V rs) (force (seen rs) fun S => left' t S xs 2)
theorem row (core xs : List Nat) (t : Nat) (rs : List Ticket) (ok : test core xs t rs = true) : Solve 3 (t::core) (later t xs) := by
  obtain ⟨c, ok⟩ := both ok
  rw [force_eq] at c
  rw [litL_eq] at ok
  obtain ⟨s, b⟩ := fill_ok _ _ ok
  exact FourSpare.row core xs t rs (List.all_eq_true.mpr fun u hu => decide_eq_true (two_ok (s u hu)).2)
    (books_ok (fun u hu => (two_ok (s u hu)).1) rs b) (left_ok xs 2 c)
end EFL13M33Three.FourSpare.Quick
