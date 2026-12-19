module
public import EFL13.M33Three.ReciprocalQuickVec
public import EFL13.M33Three.ReciprocalTwoBatchNeonSplit322
public import EFL13.M33Three.ReciprocalTwoBatchSplit332
/-!
# Drietallen rijen in één keer

`side`, `slimBits` en `reserved` werken per bit. Ze geven dus ook op één getal met alle rijen naast elkaar
de juiste uitkomst. `tri` controleert daarna alle drietallen `(r,s,t)` met één matrix per woord.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few.Quick
open EFLLanes EFLQuick EFL13Geometry Finset Outside Batch
open EFLOuter (mask)
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem side_bits {w p k : ℕ} {F f : ℕ → ℕ} (h : ∀ x < 10, Reads w p (F x) (f x)) (hk : k < w) :
    (side w F).testBit (p+k) = (side w f).testBit k := by
  unfold side eightScan
  rw [Nat.testBit_and, Nat.testBit_and]
  congr 1
  · exact (scan_bits 10 fun x hx => (scan_bits 8 fun i hi => (h x hx).shade (by omega) hk).1).2.1
  · exact (scan_bits 8 fun i hi => (Reads.scan h).1.shade (by omega) hk).2.1

noncomputable def sideQ (w : ℕ) (Fs : List ℕ) : ℕ :=
  mapF (fun y => tscan (shifts w 8 y) 0 0 0 fun a _ _ => a) Fs fun Os => tscan Os 0 0 0 fun _ b _ =>
    tscan Fs 0 0 0 fun a _ _ => tscan (shifts w 8 a) 0 0 0 fun _ b' _ => Nat.land b b'
theorem sideQ_eq (w : ℕ) (F : ℕ → ℕ) : sideQ w ((List.range 10).map F) = side w F := by
  have e : (fun y => tscan (shifts w 8 y) 0 0 0 fun a _ _ => a) = fun y => (eightScan w y).1 := by
    funext y; exact tscan_shifts w 8 y _
  rw [sideQ, mapF_eq, e, List.map_map, tscan_eq, tscan_eq, tscan_shifts]; rfl
variable (D : Stripe3.Board) (roots : Rep)
/-- `possible` en `reserved` voor alle rijen -/
noncomputable def resV (w P Q : ℕ) : ℕ := Nat.xor Q (Nat.land Q (Nat.shiftRight P (Nat.mul w 8)))
theorem res_bits {R : List Rep} {j k : ℕ} (hj : j < R.length) (hk : k < D.w) :
    (resV D.w (vec (D.w*9) (Stripe3.pack D) R) (vec (D.w*9) (possible D) R)).testBit (D.w*9*j+k) = (reserved D R[j]).testBit k := by
  change Nat.testBit (_ ^^^ (_ &&& (_ >>> (D.w*8)))) _ = _
  unfold reserved
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  rw [vec_bit _ hj (by omega), show D.w*8+(D.w*9*j+k) = D.w*9*j+(D.w*8+k) by omega, vec_bit _ hj (by omega)]

noncomputable def sideV (cut' : ℕ → ℕ) (b : Bool) (W o P : ℕ) (R : List Rep) : ℕ :=
  mapF (fun x => portion (fun x => Nat.mul o (cut W (cut' x))) b x (optV D roots W o P R x)) (List.range 10) (sideQ D.w)
theorem side_row (cut' : ℕ → ℕ) (b : Bool) {R : List Rep} {j k : ℕ} (hj : j < R.length) (hk : k < D.w) :
    (sideV D roots cut' b (D.w*9) (pk (D.w*9) (fun _ => 1) (List.range R.length)) (vec (D.w*9) (Stripe3.pack D) R) R).testBit (D.w*9*j+k) =
      (side D.w (fun x => portion cut' b x (options D roots R[j] x))).testBit k := by
  rw [sideV, mapF_eq, sideQ_eq]
  refine side_bits (fun x _ q hq => ?_) hk
  have hq' : q < D.w*9 := by omega
  have e := opt_reads D roots hj x q hq
  have c : (Nat.mul (pk (D.w*9) (fun _ => 1) (List.range R.length)) (cut (D.w*9) (cut' x))).testBit (D.w*9*j+q) = (cut' x).testBit q := by
    rw [copy_bit (cut_lt _ _) hj hq']
    change (_ &&& (2^(D.w*9)-1)).testBit q = _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hq', Bool.and_true]
  cases b
  · simp only [portion, Bool.false_eq_true, ite_false, Nat.testBit_xor, Nat.testBit_and, e, c]
  · simp only [portion, ite_true, Nat.testBit_and, e, c]

/-! ## Alle drietallen -/
/-- kolom `k` van `Z` als dicht getal; de vorm wordt nagerekend -/
noncomputable def column (W o M n Z k : ℕ) (c : ℕ → Bool) : Bool :=
  force (Nat.land (Nat.shiftRight Z k) o) fun q => force (Nat.land (Nat.mod q (Nat.sub (Nat.pow 2 (Nat.pred W)) 1)) (Nat.sub (Nat.pow 2 n) 1)) fun v =>
    both (Nat.beq (diag M o v) q) (c v)

/-- de matrix van elk woord `k`: rij `j` van `L` tegen kolom `k` van `Z` -/
noncomputable def planes (oL WZ oZ M n L Z : ℕ) (ks : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (fun c => c []) (fun k _ r c => column WZ oZ M n Z k fun v =>
    force (Nat.mul (Nat.land (Nat.shiftRight L k) oL) v) fun p => r fun ps => c (p :: ps)) ks

/-- de vereniging van de matrices bij de bits van `s` -/
noncomputable def pick (ps : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (fun _ acc => acc) (fun p _ r s acc => Bool.rec (force (Nat.lor acc p) fun acc => r (Nat.shiftRight s 1) acc) (r (Nat.shiftRight s 1) acc)
    (Nat.beq (Nat.land s 1) 0)) ps

/-- beslisboom over vier matrices: in blad `s` staat de vereniging van de gekozen matrices -/
inductive Boom where
  | blad (n : ℕ)
  | tak (l r : Boom)
noncomputable def boom (ps : List ℕ) : ℕ → (Boom → Bool) → Bool :=
  List.rec (fun a k => k (.blad a)) (fun p _ r a k => r a fun l => force (Nat.lor a p) fun b => r b fun t => k (.tak l t)) ps
noncomputable def loopT (T : Boom) : ℕ → (ℕ → ℕ → Bool) → Bool :=
  Boom.rec (fun n s k => k n s) (fun _ _ rl rr s k => Bool.rec (rr (Nat.shiftRight s 1) k) (rl (Nat.shiftRight s 1) k) (Nat.beq (Nat.land s 1) 0)) T
noncomputable def bomen (oL WZ oZ M n L Z : ℕ) (kss : List (List ℕ)) : (List Boom → Bool) → Bool :=
  List.rec (fun c => c []) (fun ks _ r c => planes oL WZ oZ M n L Z ks fun ps => boom ps 0 fun T => r fun Ts => c (T :: Ts)) kss
noncomputable def kies (Ts : List Boom) : ℕ → ℕ → ℕ → Bool :=
  List.rec (fun _ acc full => Nat.beq acc full) (fun T _ r s acc full => force s fun s => loopT T s fun n s => force (Nat.lor acc n) fun acc => r s acc full) Ts
def chop (w : ℕ) : List (List ℕ) := (List.range (Nat.succ (Nat.div w 4))).map fun a => (List.range (min 4 (w - 4*a))).map fun b => 4*a+b

/-- `S`: buitenste rijen (stroken van `9w`), `L`: rijen van de matrix (stroken van `nZ+w`), `Z`: kolommen (stroken van `W`) -/
noncomputable def tri (w W nL nZ nX L Z S : ℕ) : Bool :=
  force (pk (Nat.add nZ w) (fun _ => 1) (List.range nL)) fun oL => force (pk W (fun _ => 1) (List.range nZ)) fun oZ =>
  force (pk (Nat.pred W) (fun _ => 1) (List.range nZ)) fun M => force (Nat.mul oL (Nat.sub (Nat.pow 2 nZ) 1)) fun Full =>
  both (Nat.ble (Nat.succ nZ) W) (both (decide ((chop w).flatten = List.range w)) (bomen oL W oZ M nZ L Z (chop w) fun Ts =>
    all (fun i => kies Ts (lane (Nat.mul w 9) S i) 0 Full) (List.range nX)))

theorem column_ok {W n Z k : ℕ} {c : ℕ → Bool} (hn : n < W)
    (h : column W (pk W (fun _ => 1) (List.range n)) (pk (W-1) (fun _ => 1) (List.range n)) n Z k c = true) :
    ∃ v < 2^n, c v = true ∧ ∀ l < n, v.testBit l = true → Z.testBit (W*l+k) = true := by
  simp only [column, force_eq, both_iff] at h
  obtain ⟨a, b⟩ := h
  refine ⟨_, land_lt (full_lt n), b, fun l hl hv => ?_⟩
  have a := eq_beq a
  obtain ⟨X, rfl⟩ : ∃ X, W = X+1 := ⟨W-1, by omega⟩
  have d := diag_is (nc := X) (nd := n) (by omega) (land_lt (full_lt n) : Nat.land (Nat.mod (Nat.land (Nat.shiftRight Z k)
    (pk (X+1) (fun _ => 1) (List.range n))) (Nat.sub (Nat.pow 2 (Nat.pred (X+1))) 1)) (2^n-1) < 2^n)
  have on := congrArg (fun m : ℕ => m.testBit ((X+1)*l+0)) (d.1.symm.trans a)
  simp only at on
  rw [pk_testBit _ _ d.2 l (by omega), List.getElem?_range hl] at on
  simp only [Option.map_some, Option.getD_some] at on
  rw [ite_eq_left hv] at on
  have on : ((Z >>> k) &&& _).testBit ((X+1)*l+0) = true := on.symm.trans (by simp)
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at on
  rw [Nat.add_comm]; simpa using on.1

theorem planes_ok {V W nL n L Z : ℕ} (hV : 0 < V) (nV : n ≤ V) (hn : n < W) : ∀ (ks : List ℕ) (c : List ℕ → Bool), (∀ k ∈ ks, k < V) →
    planes (pk V (fun _ => 1) (List.range nL)) W (pk W (fun _ => 1) (List.range n)) (pk (W-1) (fun _ => 1) (List.range n)) n L Z ks c = true →
    ∃ ps : List ℕ, c ps = true ∧ ps.length = ks.length ∧ ∀ (i p : ℕ), ps[i]? = some p → ∃ k, ks[i]? = some k ∧
      ∀ j < nL, ∀ l < n, p.testBit (V*j+l) = true → L.testBit (V*j+k) = true ∧ Z.testBit (W*l+k) = true
  | [], c, _, h => ⟨[], h, rfl, by simp⟩
  | k :: ks, c, hk, h => by
    obtain ⟨v, hv, h, col⟩ := column_ok hn h
    rw [force_eq] at h
    obtain ⟨ps, a, len, b⟩ := planes_ok hV nV hn ks _ (fun k hk' => hk k (by simp [hk'])) h
    refine ⟨_, a, by simp [len], fun i p hp => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      refine ⟨k, rfl, fun j hj l hl on => ?_⟩
      subst hp
      have kW := hk k (by simp)
      have e : Nat.mul (Nat.land (Nat.shiftRight L k) (pk V (fun _ => 1) (List.range nL))) v =
          pk V (fun j => (if L.testBit (V*j+k) then 1 else 0) * v) (List.range nL) := by
        rw [← pk_mul]; congr 1
        have lt1 : ∀ j ∈ List.range nL, (if L.testBit (V*j+k) then 1 else 0) < 2^V := fun j _ => by
          split
          · exact Nat.one_lt_two_pow (by omega)
          · exact Nat.two_pow_pos _
        apply Nat.eq_of_testBit_eq; intro p
        obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < V ∧ p = V*a+b := ⟨p / V, p % V, Nat.mod_lt _ hV, (Nat.div_add_mod ..).symm⟩
        change ((L >>> k) &&& _).testBit _ = _
        rw [Nat.testBit_and, pk_testBit _ _ (fun _ _ => Nat.one_lt_two_pow (by omega)) a hb, pk_testBit _ _ lt1 a hb, Nat.testBit_shiftRight]
        by_cases ha : a < nL
        · rw [List.getElem?_range ha]
          simp only [Option.map_some, Option.getD_some]
          rcases Nat.eq_zero_or_pos b with z | bp
          · subst z; rw [show k + (V*a+0) = V*a+k by omega]; cases L.testBit (V*a+k) <;> simp
          · obtain ⟨c, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
            cases L.testBit (V*a+k) <;> simp [Nat.testBit_succ]
        · rw [List.getElem?_eq_none (by simpa using ha)]; simp
      have vV : v < 2^V := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
      rw [e, pk_testBit _ _ (fun j _ => by split <;> simp [vV]) j (by omega : l < V), List.getElem?_range hj] at on
      simp only [Option.map_some, Option.getD_some] at on
      split at on
      · rename_i t; rw [Nat.one_mul] at on; exact ⟨t, col l hl on⟩
      · simp at on
    | succ i =>
      obtain ⟨k', e, f⟩ := b i p (by simpa using hp)
      exact ⟨k', by simpa using e, f⟩

theorem pick_ok {m : ℕ} : ∀ (ps : List ℕ) (s acc : ℕ), (pick ps s acc).testBit m = true →
    acc.testBit m = true ∨ ∃ i p, ps[i]? = some p ∧ s.testBit i = true ∧ p.testBit m = true
  | [], s, acc, h => .inl h
  | p :: ps, s, acc, h => by
    change (Bool.rec (force (Nat.lor acc p) fun acc => pick ps (Nat.shiftRight s 1) acc) (pick ps (Nat.shiftRight s 1) acc)
      (Nat.beq (Nat.land s 1) 0) : ℕ).testBit m = true at h
    have lift (x : ∃ i q, ps[i]? = some q ∧ (Nat.shiftRight s 1).testBit i = true ∧ q.testBit m = true) :
        ∃ i q, (p :: ps)[i]? = some q ∧ s.testBit i = true ∧ q.testBit m = true := by
      obtain ⟨i, q, a, b, c⟩ := x
      have b : (s >>> 1).testBit i = true := b
      rw [Nat.testBit_shiftRight] at b
      exact ⟨i+1, q, by simpa using a, by rwa [Nat.add_comm], c⟩
    cases z : Nat.beq (Nat.land s 1) 0 with
    | true => rw [z] at h; exact (pick_ok ps _ _ h).imp id lift
    | false =>
      rw [z] at h
      change (force (Nat.lor acc p) fun acc => pick ps (Nat.shiftRight s 1) acc).testBit m = true at h
      rw [force_eq] at h
      rcases pick_ok ps _ _ h with h | h
      · have h : (acc ||| p).testBit m = true := h
        rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl h
        · refine .inr ⟨0, p, by simp, ?_, h⟩
          have z : ¬ (s &&& 1 = 0) := fun e => by rw [show Nat.land s 1 = 0 from e] at z; cases z
          rw [Nat.and_one_is_mod] at z
          rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
      · exact .inr (lift h)

theorem loop_boom (k : ℕ → ℕ → Bool) : ∀ (ps : List ℕ) (s a : ℕ) (c : Boom → Bool), boom ps a c = true →
    ∃ T, c T = true ∧ ∀ s k, loopT T s k = k (pick ps s a) (s >>> ps.length) := by
  intro ps
  induction ps with
  | nil => intro s a c h; exact ⟨_, h, fun s k => rfl⟩
  | cons p ps ih =>
    intro s a c h
    obtain ⟨l, h, el⟩ := ih s a _ h
    have h : force (Nat.lor a p) (fun b => boom ps b fun t => c (.tak l t)) = true := h
    rw [force_eq] at h
    obtain ⟨t, h, er⟩ := ih s _ _ h
    refine ⟨_, h, fun s k => ?_⟩
    have sh : (s >>> 1) >>> ps.length = s >>> (p :: ps).length := by rw [← Nat.shiftRight_add, List.length_cons, Nat.add_comm]
    change (Bool.rec (loopT t (Nat.shiftRight s 1) k) (loopT l (Nat.shiftRight s 1) k) (Nat.beq (Nat.land s 1) 0) : Bool) =
      k (Bool.rec (force (Nat.lor a p) fun acc => pick ps (Nat.shiftRight s 1) acc) (pick ps (Nat.shiftRight s 1) a) (Nat.beq (Nat.land s 1) 0)) _
    cases Nat.beq (Nat.land s 1) 0
    · exact (er _ _).trans (by rw [force_eq]; exact congrArg _ sh)
    · exact (el _ _).trans (congrArg _ sh)

/-- wat een gekozen plaats `m` in de vereniging betekent -/
def Says (V W nL n L Z m k : ℕ) : Prop := ∀ j < nL, ∀ l < n, m = V*j+l → L.testBit (V*j+k) = true ∧ Z.testBit (W*l+k) = true

theorem bomen_ok {V W nL n L Z : ℕ} (hV : 0 < V) (nV : n ≤ V) (hn : n < W) : ∀ (kss : List (List ℕ)) (c : List Boom → Bool),
    (∀ k ∈ kss.flatten, k < V) →
    bomen (pk V (fun _ => 1) (List.range nL)) W (pk W (fun _ => 1) (List.range n)) (pk (W-1) (fun _ => 1) (List.range n)) n L Z kss c = true →
    ∃ Ts, c Ts = true ∧ ∀ s acc full, kies Ts s acc full = true → ∀ m, full.testBit m = true → acc.testBit m = true ∨
      ∃ i k, kss.flatten[i]? = some k ∧ s.testBit i = true ∧ Says V W nL n L Z m k
  | [], c, _, h => ⟨[], h, fun s acc full e m hm => .inl (by rw [show acc = full from eq_beq e]; exact hm)⟩
  | ks :: kss, c, hk, h => by
    rw [List.flatten_cons] at hk
    obtain ⟨ps, h, len, sem⟩ := planes_ok hV nV hn ks _ (fun k hk' => hk k (List.mem_append_left _ hk')) h
    obtain ⟨T, h, eT⟩ := loop_boom (fun _ _ => true) ps 0 0 _ h
    obtain ⟨Ts, h, rest⟩ := bomen_ok hV nV hn kss _ (fun k hk' => hk k (List.mem_append_right _ hk')) h
    refine ⟨_, h, fun s acc full e m hm => ?_⟩
    have e : force s (fun s => loopT T s fun n s => force (Nat.lor acc n) fun acc => kies Ts s acc full) = true := e
    rw [force_eq, eT, force_eq] at e
    rcases rest _ _ _ e m hm with g | ⟨i, k, a, b, g⟩
    · have g : (acc ||| pick ps s 0).testBit m = true := g
      rw [Nat.testBit_or, Bool.or_eq_true] at g
      rcases g with g | g
      · exact .inl g
      · rcases pick_ok ps s 0 g with g | ⟨i, p, hp, hs, g⟩
        · simp at g
        · obtain ⟨k, hk', f⟩ := sem i p hp
          refine .inr ⟨i, k, ?_, hs, fun j hj l hl e => f j hj l hl (by rw [← e]; exact g)⟩
          rw [List.flatten_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk').1]; exact hk'
    · refine .inr ⟨ks.length+i, k, ?_, ?_, g⟩
      · rw [List.flatten_cons, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact a
      · rw [Nat.testBit_shiftRight, len] at b; exact b

theorem tri_ok {w W nL nZ nX L Z S : ℕ} (h : tri w W nL nZ nX L Z S = true) :
    ∀ i < nX, ∀ j < nL, ∀ l < nZ, ∃ k < w, S.testBit (w*9*i+k) = true ∧ L.testBit ((nZ+w)*j+k) = true ∧ Z.testBit (W*l+k) = true := by
  intro i hi j hj l hl
  simp only [tri, force_eq, both_iff, decide_eq_true_eq] at h
  obtain ⟨a, fl, h⟩ := h
  have a : nZ < W := Nat.le_of_ble_eq_true a
  obtain ⟨Ts, b, c⟩ := bomen_ok (V := nZ+w) (W := W) (by omega) (by omega) a (chop w) _ (fun k hk => by
    rw [fl] at hk; have := List.mem_range.mp hk; omega) h
  have e := all_iff.mp b i (List.mem_range.mpr hi)
  have f : (Nat.mul (pk (nZ+w) (fun _ => 1) (List.range nL)) (2^nZ-1)).testBit ((nZ+w)*j+l) = true := by
    rw [copy_bit (Nat.lt_of_lt_of_le (full_lt nZ) (Nat.pow_le_pow_right (by decide) (by omega))) hj (by omega), Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hl
  rcases c _ _ _ e _ f with f | ⟨t, k, hk, hs, g⟩
  · simp at f
  · rw [fl] at hk
    have tw : t < w := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      rwa [List.length_range] at this
    rw [List.getElem?_range tw] at hk
    obtain rfl := Option.some.inj hk
    obtain ⟨x, y⟩ := g j hj l hl rfl
    refine ⟨t, tw, ?_, x, y⟩
    have hs : ((S >>> (w*9*i)) &&& (2^(w*9)-1)).testBit t = true := hs
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hs
    exact hs.1

/-! ## De vier controles -/
noncomputable def split322 (cut' : ℕ → ℕ) (R X : List Rep) : Bool :=
  force (Nat.mul D.w 9) fun W => force (pk W (fun _ => 1) (List.range R.length)) fun o => force (vec W (Stripe3.pack D) R) fun P =>
  force (resV D.w P (vec W (possible D) R)) fun Q => force (Nat.land Q (sideV D roots cut' false W o P R)) fun L =>
  force (Nat.land Q (sideV D roots cut' true W o P R)) fun Z => force (vec (Nat.add R.length D.w) (reserved D) X) fun S =>
  force R.length fun n => force X.length fun m => tri D.w W m n n S Z L

variable {D roots}
theorem split_ok {cut' : ℕ → ℕ} {R X : List Rep} (h : split322 D roots cut' R X = true) :
    ∀ r ∈ X, ∀ s ∈ R, ∀ t ∈ R, ∃ k, (reserved D r).testBit k = true ∧
      (selectedSide D roots cut' false s).testBit k = true ∧ (selectedSide D roots cut' true t).testBit k = true := by
  simp only [split322, force_eq] at h
  intro r hr s hs t ht
  obtain ⟨i, hi, rfl⟩ := get_row hr
  obtain ⟨j, hj, rfl⟩ := get_row hs
  obtain ⟨l, hl, rfl⟩ := get_row ht
  obtain ⟨k, hk, b, a, c⟩ := tri_ok h j hj i hi l hl
  have side (b' : Bool) {j : ℕ} (hj : j < R.length) (g : (Nat.land (resV D.w (vec (D.w*9) (Stripe3.pack D) R) (vec (D.w*9) (possible D) R))
      (sideV D roots cut' b' (D.w*9) (pk (D.w*9) (fun _ => 1) (List.range R.length)) (vec (D.w*9) (Stripe3.pack D) R) R)).testBit (D.w*9*j+k) = true) :
      (selectedSide D roots cut' b' R[j]).testBit k = true := by
    have g : Nat.testBit (_ &&& _) _ = true := g
    rw [Nat.testBit_and, res_bits D hj hk, side_row D roots cut' b' hj hk] at g
    rw [selectedSide, Nat.testBit_and]; exact g
  have a : (vec (R.length+D.w) (reserved D) X).testBit _ = true := a
  rw [vec_bit _ hi (by omega)] at a
  exact ⟨k, a, side false hj b, side true hl c⟩

/-- drie rijen: `R` en `Z` tegen elkaar, `X` als korte rij -/
noncomputable def short332 (D : Stripe3.Board) (roots : Rep) (R Z X : List Rep) : Bool :=
  force (Nat.mul D.w 9) fun W => force (pk W (fun _ => 1) (List.range X.length)) fun o => force (vec W (Stripe3.pack D) X) fun P =>
  force (vec (Nat.add Z.length D.w) (possible D) R) fun L => force (vec (Nat.add Z.length D.w) (possible D) Z) fun Y =>
  force (Nat.land (vec W (possible D) X) (slimV D roots W o P X)) fun S =>
  force R.length fun nR => force Z.length fun nZ => force X.length fun nX => tri D.w (Nat.add nZ D.w) nR nZ nX L Y S
theorem short_ok {R Z X : List Rep} (h : short332 D roots R Z X = true) :
    ∀ t ∈ X, ∀ r ∈ R, ∀ s ∈ Z, ∃ k, (chosen D roots t).testBit k = true ∧ (possible D r).testBit k = true ∧ (possible D s).testBit k = true := by
  simp only [short332, force_eq] at h
  intro t ht r hr s hs
  obtain ⟨i, hi, rfl⟩ := get_row ht
  obtain ⟨j, hj, rfl⟩ := get_row hr
  obtain ⟨l, hl, rfl⟩ := get_row hs
  obtain ⟨k, hk, a, b, c⟩ := tri_ok h i hi j hj l hl
  have a : ((vec (D.w*9) (possible D) X).testBit (D.w*9*i+k) && (slimV D roots (D.w*9) (pk (D.w*9) (fun _ => 1) (List.range X.length))
      (vec (D.w*9) (Stripe3.pack D) X) X).testBit (D.w*9*i+k)) = true := (Nat.testBit_and ..).symm.trans a
  have b : (vec (Z.length+D.w) (possible D) R).testBit _ = true := b
  have c : (vec (Z.length+D.w) (possible D) Z).testBit ((Z.length+D.w)*l+k) = true := c
  rw [slim_row D roots hi hk, vec_bit _ hi (by omega)] at a
  rw [vec_bit _ hj (by omega)] at b
  rw [vec_bit _ hl (by omega)] at c
  exact ⟨k, by rw [chosen, Nat.testBit_and]; exact a, b, c⟩

theorem entry322 {cut' : ℕ → ℕ} (ok : check roots D = true)
    (test : ∀ r ∈ rowMasks roots 3, ∀ s ∈ rowMasks roots 2, ∀ t ∈ rowMasks roots 2, ∃ k, (reserved D r).testBit k = true ∧
      (selectedSide D roots cut' false s).testBit k = true ∧ (selectedSide D roots cut' true t).testBit k = true) : Entry322 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := test r m s n t o
  obtain ⟨g,w,l⟩ := colors ls ok (reservedLive b)
  obtain ⟨aa,ka⟩ := reservedOK d (fun _ q => l _ (sa q)) b
  obtain ⟨bb,kb,U,V,P,Q,uv,pq,u,v,fu,fv⟩ := halfHits ls e sb l i
  obtain ⟨cc,kc,X,Y,I,J,xy,ij,hx,hy,tx,ty⟩ := halfHits ls f sc l j
  refine ⟨g,w,aa,bb,cc,8,ka,kb,kc,X,Y,I,J,U,V,P,Q,xy,ij,hx,hy,uv,pq,u,v,?_,?_,?_,?_⟩
  · intro a
    rw [a,fu] at tx
    contradiction
  · intro a
    rw [a,fu] at ty
    contradiction
  · intro a
    rw [a,fv] at tx
    contradiction
  · intro a
    rw [a,fv] at ty
    contradiction

theorem entry332 (ok : check roots D = true)
    (test : ∀ t ∈ rowMasks roots 2, ∀ r ∈ rowMasks roots 3, ∀ s ∈ rowMasks roots 3, ∃ k, (chosen D roots t).testBit k = true ∧
      (possible D r).testBit k = true ∧ (possible D s).testBit k = true) : Entry332 roots := by
  intro T A B C ls tr ra rb rc sa sb sc x y z
  obtain ⟨r,m,d⟩ := rowList ls tr ra x sa
  obtain ⟨s,n,e⟩ := rowList ls tr rb y sb
  obtain ⟨t,o,f⟩ := rowList ls tr rc z sc
  obtain ⟨k,b,i,j⟩ := test t o r m s n
  obtain ⟨g,w,l,v,u,h⟩ := extractSlim ls ok e f sb sc j b
  exact Ready332.ofSlimFree (by omega) g w (rowOK d i (fun _ q => l _ (sa q))) v u h

/-- `Entry322` in één controle -/
noncomputable def whole322 (D : Stripe3.Board) (roots : Rep) (cut' : ℕ → ℕ) : Bool := split322 D roots cut' (rows roots 2) (rows roots 3)
theorem done322 {cut' : ℕ → ℕ} (ok : check roots D = true) (h : whole322 D roots cut' = true) : Entry322 roots :=
  entry322 ok fun r hr s hs t ht => split_ok h r (rows_mem _ _ r hr) s (rows_mem _ _ s hs) t (rows_mem _ _ t ht)
/-- `Entry332` in één controle -/
noncomputable def whole332 (D : Stripe3.Board) (roots : Rep) : Bool := short332 D roots (rows roots 3) (rows roots 3) (rows roots 2)
theorem done332 (ok : check roots D = true) (h : whole332 D roots = true) : Entry332 roots :=
  entry332 ok fun t ht r hr s hs => short_ok h t (rows_mem _ _ t ht) r (rows_mem _ _ r hr) s (rows_mem _ _ s hs)
/-- de lange lijst in twee stukken: de eerste `n` rijen en de rest -/
noncomputable def first322 (D : Stripe3.Board) (roots : Rep) (cut' : ℕ → ℕ) (n : ℕ) : Bool := split322 D roots cut' (rows roots 2) ((rows roots 3).take n)
noncomputable def rest322 (D : Stripe3.Board) (roots : Rep) (cut' : ℕ → ℕ) (n : ℕ) : Bool := split322 D roots cut' (rows roots 2) ((rows roots 3).drop n)
theorem cut_mem {Y : Type} {l : List Y} {a : Y} (n : ℕ) (h : a ∈ l) : a ∈ l.take n ∨ a ∈ l.drop n := by
  rw [← List.mem_append, List.take_append_drop]; exact h
theorem two322 {cut' : ℕ → ℕ} {n : ℕ} (ok : check roots D = true) (a : first322 D roots cut' n = true) (b : rest322 D roots cut' n = true) :
    Entry322 roots := entry322 ok fun r hr s hs t ht => by
  rcases cut_mem n (rows_mem _ _ r hr) with h | h
  · exact split_ok a r h s (rows_mem _ _ s hs) t (rows_mem _ _ t ht)
  · exact split_ok b r h s (rows_mem _ _ s hs) t (rows_mem _ _ t ht)
noncomputable def first332 (D : Stripe3.Board) (roots : Rep) (n : ℕ) : Bool := short332 D roots ((rows roots 3).take n) ((rows roots 3).take n) (rows roots 2)
noncomputable def rest332 (D : Stripe3.Board) (roots : Rep) (n : ℕ) : Bool := short332 D roots ((rows roots 3).drop n) ((rows roots 3).drop n) (rows roots 2)
noncomputable def mixed332 (D : Stripe3.Board) (roots : Rep) (n : ℕ) : Bool := short332 D roots ((rows roots 3).take n) ((rows roots 3).drop n) (rows roots 2)
theorem two332 {n : ℕ} (ok : check roots D = true) (a : first332 D roots n = true) (b : rest332 D roots n = true) (c : mixed332 D roots n = true) :
    Entry332 roots := entry332 ok fun t ht r hr s hs => by
  have ht := rows_mem _ _ t ht
  rcases cut_mem n (rows_mem _ _ r hr) with h | h <;> rcases cut_mem n (rows_mem _ _ s hs) with g | g
  · exact short_ok a t ht r h s g
  · exact short_ok c t ht r h s g
  · obtain ⟨k, x, y, z⟩ := short_ok c t ht s g r h
    exact ⟨k, x, z, y⟩
  · exact short_ok b t ht r h s g
end EFL13M33Three.QuadNine.Walk10.Few.Quick
