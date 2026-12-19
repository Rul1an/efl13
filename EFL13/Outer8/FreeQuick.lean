module
public import EFL13.Outer8.BoxTree
public import EFL13.LaneWords
/-!
# Snelle versie van `EFLFreeBox.verify`

De ankers die elke lijn nog kan krijgen en de bezette kruisingen staan als bitvelden in twee getallen, die bij
elke stap in de zoekboom worden bijgewerkt. `verify_quick` geeft dezelfde uitspraak als `verify_sound`.
-/
@[expose] public section
/-! Snelle versie van `EFLFreeBox.verify`: ankers en vrije kruisingen als bitvelden. -/
namespace EFLFreeBox.Quick
open EFLOuter8 EFLMask EFLLanes EFLRestColours EFLK8ColourScan Finset

/-! Kleuren aflezen en meteen toetsen. -/
noncomputable def scanQ (l : List Nat) : Nat → Nat → Bool :=
  List.rec (fun _ _ => true) (fun x _ r v seen => force (Nat.shiftLeft x (Nat.mul 13 (Nat.mod v 13))) fun s =>
    Bool.rec false (r (Nat.div v 13) (Nat.lor seen s)) (Nat.beq (Nat.land seen s) 0)) l
theorem both {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by cases b <;> simp_all
theorem scanQ_ok : ∀ (l : List Nat) v seen, scanQ l v seen = true → scan (l.zip (colours l v)) seen = true
  | [], _, _, _ => rfl
  | x :: l, v, seen, h => by
    change (force _ fun s => (Bool.rec false (scanQ l (Nat.div v 13) (Nat.lor seen s)) (Nat.beq (Nat.land seen s) 0) : Bool)) = true at h
    rw [force_eq] at h
    obtain ⟨a, b⟩ := both h
    change (seen &&& (x <<< (13*(v%13))) == 0 && scan (l.zip (colours l (v/13))) (seen ||| (x <<< (13*(v%13))))) = true
    rw [Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr (Nat.eq_of_beq_eq_true a), scanQ_ok l _ _ b⟩

/-- hooguit twee punten -/
noncomputable def few (m : Nat) : Bool :=
  force (Nat.land m (Nat.pred m)) fun a => Nat.beq (Nat.land a (Nat.pred a)) 0
theorem few_ok : ∀ m < 256, few m = decide ((decode 8 m).card < 3) := by decide +kernel

/-- anker `d` als bit, `d = 0` geeft niets -/
def bb (d : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.pow 2 d) 1) 31
theorem bb_bit (d a : Nat) (ha : a < 5) : (bb d).testBit a = decide (a+1 = d) := by
  change ((2^d >>> 1) &&& 31).testBit a = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow, show (31:Nat) = 2^5-1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [ha]; omega
theorem bb_lt (d : Nat) : bb d < 2^5 := Nat.lt_of_le_of_lt (Nat.and_le_right : _ ≤ 31) (by decide)

/-- wat `e` voor de ankers van lijn `m` overlaat -/
def co (e : Nat × Nat) (m : Nat) : Nat := if e.1 = m then bb e.2 else if m &&& e.1 = 0 then 31 else 31 ^^^ bb e.2
theorem co_lt (e : Nat × Nat) (m : Nat) : co e m < 2^5 := by
  unfold co; split
  · exact bb_lt _
  split
  · decide
  · exact Nat.xor_lt_two_pow (by decide) (bb_lt _)
theorem co_bit (e : Nat × Nat) (m : Nat) (a : Fin 5) :
    (co e m).testBit a.val = if e.1 = m then decide (a.val+1 = e.2) else (a.val+1 != e.2 || (m &&& e.1) == 0) := by
  have t : (31:Nat).testBit a.val = true := by
    rw [show (31:Nat) = 2^5-1 from rfl, Nat.testBit_two_pow_sub_one]; simp
  unfold co; split
  · exact bb_bit _ _ a.isLt
  split
  · rename_i h; simp [h, t]
  · rename_i h
    have z : (m &&& e.1 == 0) = false := by simpa using h
    rw [Nat.testBit_xor, t, bb_bit _ _ a.isLt, z, Bool.or_false, Bool.true_xor]
    by_cases q : a.val+1 = e.2 <;> simp [q]
def cap (except m : Nat) : Nat := if m = except ∨ (decode 8 m).card < 3 then 31 else 0
def fieldOf (except : Nat) : History → Nat → Nat
  | [], m => cap except m
  | e :: past, m => fieldOf except past m &&& co e m
theorem field_lt (except : Nat) : ∀ past m, fieldOf except past m < 2^5
  | [], m => by unfold fieldOf cap; split <;> decide
  | e :: past, m => Nat.lt_of_le_of_lt Nat.and_le_left (field_lt except past m)
theorem field_bit (except m : Nat) (a : Fin 5) : ∀ past, (fieldOf except past m).testBit a.val = possible except past m a
  | [] => by
    have t : (31:Nat).testBit a.val = true := by
      rw [show (31:Nat) = 2^5-1 from rfl, Nat.testBit_two_pow_sub_one]; simp
    unfold fieldOf cap possible; split <;> rename_i h <;> simp [h, t]
  | e :: past => by
    rw [fieldOf, Nat.testBit_and, field_bit except m a past, co_bit]
    unfold possible; rw [List.all_cons]
    cases decide (m = except ∨ (decode 8 m).card < 3) <;> simp [Bool.and_comm]

/-- bezette kruisingen: veld `d` heeft een bit per punt -/
def used : History → Nat
  | [] => 0
  | e :: past => used past ||| (e.1 <<< (8*e.2))
theorem used_bit {d x : Nat} (hx : x < 8) : ∀ past : History, (∀ e ∈ past, e.1 < 256) →
    (used past).testBit (8*d+x) = past.any (fun e => e.2 == d && e.1.testBit x)
  | [], _ => by simp [used]
  | e :: past, h => by
    rw [used, Nat.testBit_or, used_bit hx past fun f hf => h f (by simp [hf]), List.any_cons, Bool.or_comm, Nat.testBit_shiftLeft]
    congr 1
    by_cases q : e.2 = d
    · subst q; simp
    · have : (decide (8*d+x ≥ 8*e.2) && e.1.testBit (8*d+x-8*e.2)) = false := by
        by_cases g : 8*d+x ≥ 8*e.2
        · have : e.1.testBit (8*d+x-8*e.2) = false := Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (h e (by simp)) (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ _ by omega)))
          simp [this]
        · simp [g]
      rw [this]; simp [q]

/-! De lijnen van een blad. -/
def crossing : List (Nat × Nat) := (List.range 5).flatMap fun a => (List.range 8).map fun x => (8*(a+1)+x, 2^a+2^(5+x))
def table : List (Nat × Nat) := [(8,33),(9,65),(10,129),(11,257),(12,513),(13,1025),(14,2049),(15,4097),
  (16,34),(17,66),(18,130),(19,258),(20,514),(21,1026),(22,2050),(23,4098),(24,36),(25,68),(26,132),(27,260),(28,516),(29,1028),(30,2052),(31,4100),
  (32,40),(33,72),(34,136),(35,264),(36,520),(37,1032),(38,2056),(39,4104),(40,48),(41,80),(42,144),(43,272),(44,528),(45,1040),(46,2064),(47,4112)]
theorem table_eq : table = crossing := by decide +kernel
noncomputable def open' (U : Nat) (l : List (Nat × Nat)) : List Nat :=
  List.rec [] (fun p _ r => Bool.rec r (p.2 :: r) (Nat.beq (Nat.land (Nat.shiftRight U p.1) 1) 0)) l
noncomputable def linesQ (rest : List Nat) (s : List Nat) : Nat → List Nat :=
  List.rec (fun _ => rest) (fun m _ r A => Nat.lor m (Nat.land A 31) :: r (Nat.shiftRight A 5)) s

theorem bit0 (U p : Nat) : Nat.beq (Nat.land (Nat.shiftRight U p) 1) 0 = !U.testBit p := by
  change Nat.beq ((U >>> p) &&& 1) 0 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (U / 2^p) with h | h <;> rw [h] <;> rfl
theorem open_eq (U : Nat) : ∀ l : List (Nat × Nat), open' U l = (l.filter fun p => !U.testBit p.1).map Prod.snd
  | [] => rfl
  | p :: l => by
    change (Bool.rec (open' U l) (p.2 :: open' U l) (Nat.beq (Nat.land (Nat.shiftRight U p.1) 1) 0) : List Nat) = _
    rw [bit0, List.filter_cons, open_eq U l]
    cases U.testBit p.1 <;> rfl

theorem mask_cross : ∀ a : Fin 5, ∀ x : Fin 8, mask (cross a x) = 2^a.val + 2^(5+x.val) := by decide +kernel
theorem cross_list (U : Nat) (past : History) (hU : U = used past) (small : ∀ e ∈ past, e.1 < 256) :
    open' U table = ((List.finRange 5).flatMap (fun a => ((List.finRange 8).filter (freeAt past a)).map (cross a))).map mask := by
  subst hU
  rw [open_eq, table_eq, crossing, List.filter_flatMap, List.map_flatMap, List.map_flatMap]
  have r5 : List.range 5 = (List.finRange 5).map Fin.val := by decide
  have r8 : List.range 8 = (List.finRange 8).map Fin.val := by decide
  rw [r5, List.flatMap_map]
  have gen : ∀ l : List (Fin 5), (l.flatMap fun a => List.map Prod.snd (List.filter (fun p => !(used past).testBit p.1)
      (List.map (fun x => (8*(a.val+1)+x, 2^a.val+2^(5+x))) (List.range 8)))) =
      l.flatMap fun a => List.map mask (List.map (cross a) (List.filter (freeAt past a) (List.finRange 8))) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ih]
      congr 1
      rw [List.filter_map, List.map_map, List.map_map, r8, List.filter_map, List.map_map]
      have e : List.filter (((fun p : Nat × Nat => !(used past).testBit p.1) ∘ fun x => (8*(a.val+1)+x, 2^a.val+2^(5+x))) ∘ Fin.val) (List.finRange 8) =
          List.filter (freeAt past a) (List.finRange 8) := by
        apply List.filter_congr
        intro x _
        change (!(used past).testBit (8*(a.val+1)+x.val)) = _
        rw [used_bit x.isLt past small]; rfl
      rw [e]
      exact List.map_congr_left fun x _ => (mask_cross a x).symm
  exact gen _

theorem mask_top (m : Nat) (a : Fin 13) : a ∈ top m ↔ 5 ≤ a.val ∧ m.testBit (a.val-5) = true := by
  unfold top
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := (mem_filter.mp hx).2
    exact ⟨Nat.le_add_right 5 _, by change m.testBit (5 + x.val - 5) = true; rw [Nat.add_sub_cancel_left]; exact this⟩
  · rintro ⟨h, b⟩
    exact ⟨⟨a.val-5, by omega⟩, mem_filter.mpr ⟨mem_univ _, b⟩, Fin.ext (by change 5 + (a.val-5) = a.val; omega)⟩
theorem mask_super (except m : Nat) (past : History) (hm : m < 256) :
    mask (superLine except past m) = (m <<< 5) ||| fieldOf except past m := by
  have lt : (m <<< 5) ||| fieldOf except past m < 2^13 := by
    refine Nat.or_lt_two_pow ?_ (Nat.lt_of_lt_of_le (field_lt ..) (by decide))
    rw [Nat.shiftLeft_eq]; omega
  rw [← mask_decode lt]
  congr 1
  ext z
  rw [superLine, mem_union, mask_top, mem_image]
  change _ ↔ z ∈ univ.filter _
  rw [mem_filter, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨mem_univ _, .inl (by simp [a, b])⟩
    · refine ⟨mem_univ _, .inr ?_⟩
      change (fieldOf except past m).testBit a.val = true
      rw [field_bit]; exact (mem_filter.mp ha).2
  · rintro ⟨_, h | h⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact .inl h
    · have small : z.val < 5 := by
        by_contra no
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (field_lt except past m) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp no)))] at h
        cases h
      refine .inr ⟨⟨z.val, small⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [← field_bit]; exact h
theorem mask_base : mask base = 31 := by decide +kernel

theorem lines_eq (except : Nat) (past : History) (rest : List Nat) : ∀ s : List Nat, (∀ m ∈ s, m < 256) →
    linesQ rest (s.map (Nat.shiftLeft · 5)) (pk 5 (fieldOf except past) s) = (s.map (superLine except past)).map mask ++ rest
  | [], _ => rfl
  | m :: s, h => by
    have f := field_lt except past m
    have a : Nat.land (pk 5 (fieldOf except past) (m :: s)) 31 = fieldOf except past m := by
      change _ &&& (2^5-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, pk_cons, Nat.mul_add_mod, Nat.mod_eq_of_lt f]
    have b : Nat.shiftRight (pk 5 (fieldOf except past) (m :: s)) 5 = pk 5 (fieldOf except past) s := by
      change _ >>> 5 = _
      rw [Nat.shiftRight_eq_div_pow, pk_cons, Nat.mul_add_div (Nat.two_pow_pos 5), Nat.div_eq_of_lt f, Nat.add_zero]
    change Nat.lor (Nat.shiftLeft m 5) (Nat.land _ 31) :: linesQ rest (s.map (Nat.shiftLeft · 5)) (Nat.shiftRight _ 5) = _
    rw [a, b, lines_eq except past rest s fun x hx => h x (by simp [hx])]
    rw [List.map_cons, List.map_cons, List.cons_append, mask_super except m past (h m (by simp))]; rfl

noncomputable def leafQ (L : List Nat) (A U v : Nat) : Bool := scanQ (31 :: linesQ (open' U table) L A) v 0
theorem leaf_ok {except : Nat} {s : List Nat} {past : History} {v : Nat} (bound : ∀ m ∈ s, m < 256) (small : ∀ e ∈ past, e.1 < 256)
    (h : leafQ (s.map (Nat.shiftLeft · 5)) (pk 5 (fieldOf except past) s) (used past) v = true) : boxTest except s past v = true := by
  have := scanQ_ok _ _ _ h
  have e : 31 :: linesQ (open' (used past) table) (s.map (Nat.shiftLeft · 5)) (pk 5 (fieldOf except past) s) =
      (superLines except s past).map mask := by
    rw [lines_eq except past _ s bound, cross_list _ past rfl small, superLines, List.map_cons, mask_base, List.map_append]
  rw [e] at this; exact this
end EFLFreeBox.Quick

/-! De zoekboom: ankervelden en bezette kruisingen worden bij elke stap bijgewerkt. -/
namespace EFLFreeBox.Quick
open EFLOuter8 EFLMask EFLLanes EFLRestColours EFLK8ColourScan Finset

structure Row where
  m : Nat
  c : Nat
  o : Nat
  big : Bool

/-- lijnen die `m` raken, en `m` zelf: een strook van vijf bits per lijn -/
def hitC (m n : Nat) : Nat := if m = n then 0 else if n &&& m = 0 then 0 else 1
def hitO (m n : Nat) : Nat := if m = n then 1 else 0
noncomputable def hc (m n : Nat) : Nat := Bool.rec (Bool.rec 1 0 (Nat.beq (Nat.land n m) 0)) 0 (Nat.beq m n)
noncomputable def ho (m n : Nat) : Nat := Bool.rec 0 1 (Nat.beq m n)
theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases e : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h
theorem hc_eq (m n : Nat) : hc m n = hitC m n := by
  unfold hc hitC; rw [beq_dec, beq_dec]
  change (Bool.rec (Bool.rec 1 0 (decide (n &&& m = 0))) 0 (decide (m = n)) : Nat) = _
  by_cases a : m = n <;> by_cases b : n &&& m = 0 <;> simp [a, b]
theorem ho_eq (m n : Nat) : ho m n = hitO m n := by
  unfold ho hitO; rw [beq_dec]; by_cases a : m = n <;> simp [a]
def bigOf (except m : Nat) : Bool := decide (m ≠ except ∧ 3 ≤ (decode 8 m).card)
noncomputable def rowOf (s : List Nat) (except m : Nat) : Row := ⟨m, pk 5 (hitC m) s, pk 5 (hitO m) s, bigOf except m⟩

noncomputable def step (full c o b A : Nat) : Nat :=
  Nat.land A (Nat.xor full (Nat.add (Nat.mul c b) (Nat.mul o (Nat.xor 31 b))))
theorem step_eq (except : Nat) (s : List Nat) (past : History) (e : Nat × Nat) :
    step (pk 5 (fun _ => 31) s) (pk 5 (hitC e.1) s) (pk 5 (hitO e.1) s) (bb e.2) (pk 5 (fieldOf except past) s) =
      pk 5 (fieldOf except (e :: past)) s := by
  have b := bb_lt e.2
  have nb : 31 ^^^ bb e.2 < 2^5 := Nat.xor_lt_two_pow (by decide) b
  have hC : Is 5 s (pk 5 (hitC e.1) s) (hitC e.1) := Is.of _ fun n _ => by unfold hitC; split <;> [decide; split <;> decide]
  have hO : Is 5 s (pk 5 (hitO e.1) s) (hitO e.1) := Is.of _ fun n _ => by unfold hitO; split <;> decide
  have hF : Is 5 s (pk 5 (fun _ => 31) s) (fun _ => 31) := Is.of _ fun _ _ => by decide
  have hA : Is 5 s (pk 5 (fieldOf except past) s) (fieldOf except past) := Is.of _ fun n _ => field_lt ..
  have r := hA.land (hF.xor ((hC.mul (bb e.2) (fun n _ => by unfold hitC; split <;> [simp; split <;> [simp; simpa using b]])).add
    (hO.mul (31 ^^^ bb e.2) (fun n _ => by unfold hitO; split <;> [simpa using nb; simp])) (fun n _ => by
      unfold hitC hitO; split <;> [simpa using nb; split <;> [simp; simpa using b]])))
  refine r.1.trans (pk_congr fun n _ => ?_)
  change fieldOf except past n &&& (31 ^^^ (hitC e.1 n * bb e.2 + hitO e.1 n * (31 ^^^ bb e.2))) = fieldOf except past n &&& co e n
  congr 1
  unfold hitC hitO co
  by_cases h : e.1 = n
  · simp only [h, ite_true, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · simp only [h, ite_false, Nat.zero_mul, Nat.add_zero]
    by_cases g : n &&& e.1 = 0
    · simp [g]
    · simp [g]

noncomputable def ok6 (w : Row) (hi U d : Nat) : Bool :=
  Bool.rec (Bool.rec (Bool.rec false (Nat.beq (Nat.land (Nat.shiftRight U (Nat.mul 8 d)) w.m) 0) (Nat.blt d (Nat.add hi 2))) false w.big) true (Nat.beq d 0)
noncomputable def top' (a b : Nat) : Nat := Bool.rec a b (Nat.ble a b)
theorem top_eq (a b : Nat) : top' a b = max a b := by
  unfold top'
  cases h : Nat.ble a b with
  | true => exact (Nat.max_eq_right (Nat.le_of_ble_eq_true h)).symm
  | false =>
    have : ¬ a ≤ b := fun g => by rw [Nat.ble_eq_true_of_le g] at h; cases h
    have g : b ≤ a := by omega
    exact (Nat.max_eq_left g).symm

noncomputable def fork (w : Row) (full hi A U : Nat) (r : Nat → Nat → Nat → Cert → Bool) (ds : List Nat) : List Cert → Bool :=
  List.rec (fun ts => List.rec true (fun _ _ _ => false) ts)
    (fun d _ q ts => Bool.rec (q ts) (List.rec false (fun t ts' _ => Bool.rec false (q ts')
      (force (bb d) fun b => force (step full w.c w.o b A) fun A' => force (Nat.lor U (Nat.shiftLeft w.m (Nat.mul 8 d))) fun U' =>
        force (top' hi d) fun hi' => r hi' A' U' t)) ts) (ok6 w hi U d)) ds
noncomputable def ver (L : List Nat) (full : Nat) (rows : List Row) : Nat → Nat → Nat → Cert → Bool :=
  List.rec (fun _ A U t => Cert.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (fun v => leafQ L A U v) (fun _ _ => false) true (fun _ _ _ _ => true) t)
    (fun w _ r hi A U t => Cert.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (fun v => leafQ L A U v)
      (fun ts _ => fork w full hi A U r [0,1,2,3,4,5] ts) true (fun _ _ _ _ => true) t) rows

theorem used_free {past : History} (small : ∀ e ∈ past, e.1 < 256) {m : Nat} (hm : m < 256) (d : Nat) :
    Nat.beq (Nat.land (Nat.shiftRight (used past) (Nat.mul 8 d)) m) 0 = past.all (fun e => d != e.2 || (m &&& e.1) == 0) := by
  rw [beq_dec, Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
  change ((used past) >>> (8*d)) &&& m = 0 ↔ _
  constructor
  · intro z e he
    by_cases q : d = e.2
    · have : m &&& e.1 = 0 := by
        apply Nat.eq_of_testBit_eq; intro x
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_contra no
        obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (by simpa using no : (m.testBit x && e.1.testBit x) = true)
        have hx : x < 8 := by
          by_contra g
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ x by omega)))] at a; cases a
        have := congrArg (·.testBit x) z
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, used_bit hx past small, a, Bool.and_true, Nat.zero_testBit] at this
        rw [List.any_eq_false] at this
        exact this e he (by simp [q, b])
      simp [this]
    · simp [q]
  · intro h
    apply Nat.eq_of_testBit_eq; intro x
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftRight]
    by_cases hx : x < 8
    · rw [used_bit hx past small]
      cases b : m.testBit x with
      | false => simp
      | true =>
        rw [Bool.and_true, List.any_eq_false]
        intro e he
        have := h e he
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro q c
        rcases this with g | g
        · exact g q.symm
        · have := congrArg (·.testBit x) g
          simp [b, c] at this
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ x by omega)))]; simp

theorem ok6_eq {s : List Nat} {except m : Nat} {past : History} (small : ∀ e ∈ past, e.1 < 256) (hm : m < 256) (hi d : Nat) :
    ok6 (rowOf s except m) hi (used past) d = (decide (d = 0 ∨ (bigOf except m = false ∧ d < hi+2)) && compatible m d past) := by
  unfold ok6 rowOf; rw [used_free small hm, beq_dec]
  by_cases z : d = 0
  · subst z; simp [compatible]
  · have lt : Nat.blt d (Nat.add hi 2) = decide (d < hi+2) := by
      rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
    have c : compatible m d past = past.all (fun e => d != e.2 || (m &&& e.1) == 0) := by
      have z' : (d == 0) = false := by simpa using z
      unfold compatible; simp only [z', Bool.false_or]
    rw [lt, c]
    cases bigOf except m <;> by_cases g : d < hi+2 <;> simp [z, g]

theorem next_eq (except m hi : Nat) (past : History) :
    next except m hi past = [0,1,2,3,4,5].filter (fun d => decide (d = 0 ∨ (bigOf except m = false ∧ d < hi+2)) && compatible m d past) := by
  unfold next
  rw [← List.filter_filter]
  have : ([0,1,2,3,4,5].filter fun d => compatible m d past).filter (fun d => decide (d = 0 ∨ (bigOf except m = false ∧ d < hi+2))) =
      ([0,1,2,3,4,5].filter fun d => decide (d = 0 ∨ (bigOf except m = false ∧ d < hi+2))).filter fun d => compatible m d past := by
    rw [List.filter_filter, List.filter_filter]; exact List.filter_congr fun _ _ => Bool.and_comm _ _
  first
  | rw [this]; congr 1
    unfold bigOf
    by_cases b : m ≠ except ∧ 3 ≤ (decode 8 m).card
    · simp [b]
    · rw [ite_eq_right b, decide_eq_false b]
      rcases (by omega : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 ∨ 4 ≤ hi) with h | h | h | h | h
      · subst h; rfl
      · subst h; rfl
      · subst h; rfl
      · subst h; rfl
      · rw [Nat.min_eq_left (by omega)]
        symm; apply List.filter_eq_self.mpr
        intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rw [decide_eq_true_eq]; right; exact ⟨rfl, by omega⟩

theorem fork_ok {s : List Nat} {except m hi : Nat} {past : History} {test : Nat → Cert → Bool} {r : Nat → Nat → Nat → Cert → Bool}
    (small : ∀ e ∈ past, e.1 < 256) (hm : m < 256)
    (hr : ∀ d t, r (max hi d) (pk 5 (fieldOf except ((m,d)::past)) s) (used ((m,d)::past)) t = true → test d t = true) :
    ∀ (ds : List Nat) (ts : List Cert), fork (rowOf s except m) (pk 5 (fun _ => 31) s) hi (pk 5 (fieldOf except past) s) (used past) r ds ts = true →
      aligned test (ds.filter fun d => decide (d = 0 ∨ (bigOf except m = false ∧ d < hi+2)) && compatible m d past) ts = true
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | d :: ds, ts, h => by
    change (Bool.rec (fork _ _ _ _ _ r ds ts) (List.rec false (fun t ts' _ => Bool.rec false (fork (rowOf s except m) (pk 5 (fun _ => 31) s) hi (pk 5 (fieldOf except past) s) (used past) r ds ts')
      (force (bb d) fun b => force (step (pk 5 (fun _ => 31) s) (pk 5 (hitC m) s) (pk 5 (hitO m) s) b (pk 5 (fieldOf except past) s)) fun A' =>
        force (Nat.lor (used past) (Nat.shiftLeft m (Nat.mul 8 d))) fun U' => force (top' hi d) fun hi' => r hi' A' U' t)) ts)
      (ok6 (rowOf s except m) hi (used past) d) : Bool) = true at h
    rw [ok6_eq small hm] at h
    rw [List.filter_cons]
    cases g : (decide (d = 0 ∨ (bigOf except m = false ∧ d < hi+2)) && compatible m d past) with
    | false => rw [g] at h; simpa using fork_ok small hm hr ds ts h
    | true =>
      rw [g] at h
      cases ts with
      | nil => cases h
      | cons t ts =>
        obtain ⟨a, b⟩ := both h
        simp only [force_eq] at a
        rw [step_eq except s past (m,d), top_eq] at a
        simp only [ite_true, aligned, Bool.and_eq_true]
        exact ⟨hr d t a, fork_ok small hm hr ds ts b⟩

theorem ver_ok {except : Nat} {s : List Nat} (bound : ∀ m ∈ s, m < 256) : ∀ (ms : List Nat) (hi : Nat) (past : History) (t : Cert),
    (∀ m ∈ ms, m < 256) → (∀ e ∈ past, e.1 < 256) →
    ver (s.map (Nat.shiftLeft · 5)) (pk 5 (fun _ => 31) s) (ms.map (rowOf s except)) hi (pk 5 (fieldOf except past) s) (used past) t = true →
      verify except s ms hi past t = true
  | [], hi, past, .leaf v, _, small, h => by rw [verify]; exact leaf_ok bound small h
  | [], hi, past, .fork ts, _, _, h => by cases h
  | m :: ms, hi, past, .leaf v, _, small, h => by rw [verify]; exact leaf_ok bound small h
  | m :: ms, hi, past, .fork ts, hm, small, h => by
    rw [verify, next_eq]
    refine fork_ok small (hm m (by simp)) (s := s) (fun d t g => ?_) _ ts h
    exact ver_ok bound ms _ _ t (fun x hx => hm x (by simp [hx])) (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hm m (by simp)
      · exact small e he) g

/-! Begintoestand, alles uitgerekend. -/
noncomputable def capQ (except m : Nat) : Nat := Bool.rec (Bool.rec 0 31 (few m)) 31 (Nat.beq m except)
theorem capQ_eq {except m : Nat} (hm : m < 256) : capQ except m = cap except m := by
  unfold capQ cap; rw [beq_dec, few_ok m hm]
  by_cases a : m = except
  · simp [a]
  · by_cases b : (decode 8 m).card < 3 <;> simp [a, b]
noncomputable def bigQ (except m : Nat) : Bool := Bool.rec (Bool.rec true false (few m)) false (Nat.beq m except)
theorem bigQ_eq {except m : Nat} (hm : m < 256) : bigQ except m = bigOf except m := by
  unfold bigQ bigOf; rw [beq_dec, few_ok m hm]
  by_cases a : m = except
  · simp [a]
  · by_cases b : (decode 8 m).card < 3 <;> simp [a, b] <;> omega
noncomputable def rowsQ {α : Type} (s : List Nat) (except : Nat) (ms : List Nat) : (List Row → α) → α :=
  List.rec (fun k => k []) (fun m _ r k => force m fun m => force (pk 5 (hc m) s) fun c => force (pk 5 (ho m) s) fun o =>
    r fun l => k (⟨m, c, o, bigQ except m⟩ :: l)) ms
theorem rowsQ_eq {α : Type} (s : List Nat) (except : Nat) : ∀ (ms : List Nat) (k : List Row → α), (∀ m ∈ ms, m < 256) →
    rowsQ s except ms k = k (ms.map (rowOf s except))
  | [], _, _ => rfl
  | m :: ms, k, h => by
    change (force m fun m => force (pk 5 (hc m) s) fun c => force (pk 5 (ho m) s) fun o => rowsQ s except ms fun l => k (⟨m, c, o, bigQ except m⟩ :: l)) = _
    simp only [force_eq]
    rw [rowsQ_eq s except ms _ fun x hx => h x (by simp [hx]), bigQ_eq (h m (by simp)),
      pk_congr (fun n _ => hc_eq m n), pk_congr (fun n _ => ho_eq m n)]; rfl
noncomputable def start {α : Type} (full : Nat) (s : List Nat) (except : Nat) (past : History) : (Nat → Nat → α) → α :=
  List.rec (fun k => force (pk 5 (capQ except) s) fun A => k A 0) (fun e _ r k => r fun A U =>
    force (step full (pk 5 (hc e.1) s) (pk 5 (ho e.1) s) (bb e.2) A) fun A => force (Nat.lor U (Nat.shiftLeft e.1 (Nat.mul 8 e.2))) fun U => k A U) past
theorem start_eq {α : Type} {s : List Nat} {except : Nat} (bound : ∀ m ∈ s, m < 256) : ∀ (past : History) (k : Nat → Nat → α),
    start (pk 5 (fun _ => 31) s) s except past k = k (pk 5 (fieldOf except past) s) (used past)
  | [], k => by
    change (force (pk 5 (capQ except) s) fun A => k A 0) = _
    rw [force_eq, pk_congr fun m hm => capQ_eq (bound m hm)]; rfl
  | e :: past, k => by
    change start (pk 5 (fun _ => 31) s) s except past (fun A U => force (step _ (pk 5 (hc e.1) s) (pk 5 (ho e.1) s) (bb e.2) A) fun A =>
      force (Nat.lor U (Nat.shiftLeft e.1 (Nat.mul 8 e.2))) fun U => k A U) = _
    rw [start_eq bound past]
    simp only [force_eq]
    rw [pk_congr (fun n _ => hc_eq e.1 n), pk_congr (fun n _ => ho_eq e.1 n), step_eq]; rfl
noncomputable def litL {α : Type} (f : Nat → Nat) (l : List Nat) : (List Nat → α) → α :=
  List.rec (fun k => k []) (fun m _ r k => force (f m) fun x => r fun t => k (x :: t)) l
theorem litL_eq {α : Type} (f : Nat → Nat) : ∀ (l : List Nat) (k : List Nat → α), litL f l k = k (l.map f)
  | [], _ => rfl
  | m :: l, k => by
    change (force (f m) fun x => litL f l fun t => k (x :: t)) = _
    rw [force_eq, litL_eq f l]; rfl

/-- de hele controle -/
noncomputable def check (except : Nat) (s ms : List Nat) (hi : Nat) (past : History) (t : Cert) : Bool :=
  litL (Nat.shiftLeft · 5) s fun L => force (pk 5 (fun _ => 31) s) fun full => rowsQ s except ms fun rows =>
    start full s except past fun A U => ver L full rows hi A U t
end EFLFreeBox.Quick
namespace EFLFreeBox
open EFLOuter8 EFLMask
theorem verify_quick {s : List Nat} (bound : ∀ m ∈ s, m < 256) (sizes : ∀ m ∈ s, 2 ≤ (decode 8 m).card) (except : Nat)
    (remaining : List Nat) (hi : Nat) (past : History) (cert : Cert) (sub : ∀ m ∈ remaining, m ∈ s) (nd : remaining.Nodup)
    (seen : ∀ e ∈ past, e.1 ∈ s ∧ e.1 ∉ remaining) (ok : Quick.check except s remaining hi past cert = true) :
    CoverNode except s remaining hi past := by
  refine verify_sound bound sizes except remaining hi past cert sub nd seen ?_
  have hm : ∀ m ∈ remaining, m < 256 := fun m h => bound m (sub m h)
  rw [Quick.check, Quick.litL_eq, EFLLanes.force_eq, Quick.rowsQ_eq s except remaining _ hm, Quick.start_eq bound] at ok
  exact Quick.ver_ok bound remaining hi past cert hm (fun e he => bound _ (seen e he).1) ok
end EFLFreeBox

