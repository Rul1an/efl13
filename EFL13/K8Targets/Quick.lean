module
public import EFL13.K8Targets.Basis
public import EFL13.LaneWords
/-!
# Snelle kleurtoets voor acht buitenpunten

`valid_quick` geeft dezelfde uitspraak als `valid`, maar loopt alleen langs de gezette bits en leest elke
kleur direct af.
-/
@[expose] public section
/-! Snelle versie van `EFLK8ColourFast.accepts`: alleen langs de gezette bits. -/
namespace EFLK8Targets.Quick
open EFLLanes EFLK8Packing EFLK8ColourScan EFLK8ColourFast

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

/-- loop alle bits van `s` af, van hoog naar laag -/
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

/-- de 28 buitenlijnen, dertien bits per lijn -/
noncomputable def ext (i : Nat) : Nat := Nat.land (Nat.shiftRight 0xc00500180120050018022009002800c021008802400a00301040420110048014006040810404201100480140060 (Nat.mul 13 i)) 8191
theorem ext_eq : ∀ i < 28, ext i = exterior (edges.getD i (0,0)) := by decide +kernel
theorem zip_eq : edges.zipIdx = (List.range 28).map fun i => (edges.getD i (0,0), i) := by decide +kernel

theorem lines_loop {g : Nat → Nat} {G : Nat × Nat → Nat} (hg : ∀ i < 28, g i = G (edges.getD i (0,0))) (w : Nat) (tl : List Nat) :
    loop (fun i t => g i :: t) 28 (Nat.land w 268435455) tl = (edges.zipIdx.filter (fun t => w.testBit t.2)).map (fun t => G t.1) ++ tl := by
  have lt : Nat.land w 268435455 < 2^28 := Nat.lt_of_le_of_lt (Nat.and_le_right : _ ≤ 268435455) (by decide)
  have same : bits 28 (Nat.land w 268435455) = bits 28 w := List.filter_congr fun j hj => by
    change (w &&& 268435455).testBit j = _
    rw [Nat.testBit_and, show (268435455:Nat) = 2^28-1 from rfl, Nat.testBit_two_pow_sub_one]; simp [List.mem_range.mp hj]
  rw [loop_eq _ _ _ _ lt, same, zip_eq, List.filter_map, List.map_map]
  have fold : ∀ l : List Nat, l.foldr (fun i t => g i :: t) tl = l.map g ++ tl := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, ih]; rfl
  rw [fold]
  congr 1
  exact List.map_congr_left fun i hi => hg i (List.mem_range.mp (List.mem_filter.mp hi).1)

noncomputable def free (w p : Nat) (tl : List Nat) : List Nat :=
  List.rec tl (fun q _ r => Bool.rec r (Nat.add p q.2 :: r) (Nat.beq (Nat.land w q.1) 0))
    [(127,32),(8065,64),(254082,128),(3940612,256),(29639176,512),(105415696,1024),(177276960,2048),(220336192,4096)]
theorem free_eq (w a : Nat) (tl : List Nat) : free w (Nat.pow 2 a) tl =
    ((List.range 8).filter (fun x => w &&& incident[x]! == 0)).map (fun x => 2^a + 2^(5+x)) ++ tl := by
  have t : [(127,32),(8065,64),(254082,128),(3940612,256),(29639176,512),(105415696,1024),(177276960,2048),(220336192,4096)] =
      (List.range 8).map fun x => (incident[x]!, 2^(5+x)) := by decide +kernel
  unfold free; rw [t]
  generalize List.range 8 = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.filter_cons]
    change (Bool.rec _ (Nat.add (Nat.pow 2 a) (2^(5+x)) :: _) (Nat.beq (w &&& incident[x]!) 0) : List Nat) = _
    rw [ih]
    by_cases h : w &&& incident[x]! = 0
    · rw [h]; rfl
    · have b : Nat.beq (w &&& incident[x]!) 0 = false := by
        cases e : Nat.beq (w &&& incident[x]!) 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) h
      have c : (w &&& incident[x]! == 0) = false := by simpa using h
      rw [b, c]; rfl

noncomputable def own (w p : Nat) (tl : List Nat) : List Nat :=
  loop (fun i t => Nat.add (ext i) p :: t) 28 (Nat.land w 268435455) tl
noncomputable def lineQ (a b c d e : Nat) : List Nat :=
  31 :: own a 1 (own b 2 (own c 4 (own d 8 (loop (fun i t => ext i :: t) 28 (Nat.land (Nat.xor 268435455 (Nat.land 268435455 (Nat.lor (Nat.lor a b) (Nat.lor c d)))) 268435455)
    (free a 1 (free b 2 (free c 4 (free d 8 (free e 16 [])))))))))
theorem line_eq (ms : List Nat) : lineQ (ms[0]?.getD 0) (ms[1]?.getD 0) (ms[2]?.getD 0) (ms[3]?.getD 0) (ms[4]?.getD 0) = quickLines ms := by
  have o (a : Nat) (tl : List Nat) : own (ms[a]?.getD 0) (2^a) tl =
      (edges.zipIdx.filter (fun t => owned ms a t.2)).map (fun t => exterior t.1 + 2^a) ++ tl :=
    lines_loop (G := fun e => exterior e + 2^a) (fun i hi => by rw [ext_eq i hi]; rfl) _ tl
  have r (tl : List Nat) : loop (fun i t => ext i :: t) 28 (Nat.land (Nat.xor 268435455 (Nat.land 268435455 (Nat.lor (Nat.lor (ms[0]?.getD 0) (ms[1]?.getD 0)) (Nat.lor (ms[2]?.getD 0) (ms[3]?.getD 0))))) 268435455) tl =
      (edges.zipIdx.filter (fun t => !((List.range 4).any (fun a => owned ms a t.2)))).map (fun t => exterior t.1) ++ tl := by
    rw [lines_loop (G := exterior) ext_eq]
    congr 2
    apply List.filter_congr
    intro t ht
    have lt : t.2 < 28 := by rw [zip_eq] at ht; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht; exact List.mem_range.mp hi
    have m : (268435455:Nat).testBit t.2 = true := by
      rw [show (268435455:Nat) = 2^28-1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using lt
    change (268435455 ^^^ (268435455 &&& (((ms[0]?.getD 0) ||| (ms[1]?.getD 0)) ||| ((ms[2]?.getD 0) ||| (ms[3]?.getD 0))))).testBit t.2 = _
    rw [Nat.testBit_xor, Nat.testBit_and, m, show List.range 4 = [0,1,2,3] from rfl]
    simp only [List.any_cons, List.any_nil, owned, Nat.testBit_or, Bool.true_and, Bool.true_xor, Bool.or_false, Bool.or_assoc]
  have f (a : Nat) (tl : List Nat) : free (ms[a]?.getD 0) (2^a) tl =
      ((List.range 8).filter (fun x => ms[a]?.getD 0 &&& incident[x]! == 0)).map (fun x => 2^a + 2^(5+x)) ++ tl := free_eq _ a tl
  have o0 := o 0; have o1 := o 1; have o2 := o 2; have o3 := o 3
  have f0 := f 0; have f1 := f 1; have f2 := f 2; have f3 := f 3; have f4 := f 4
  simp only [show (2:Nat)^0 = 1 from rfl, show (2:Nat)^1 = 2 from rfl, show (2:Nat)^2 = 4 from rfl, show (2:Nat)^3 = 8 from rfl, show (2:Nat)^4 = 16 from rfl] at o0 o1 o2 o3 f0 f1 f2 f3 f4
  rw [lineQ, o0, o1, o2, o3, r, f0, f1, f2, f3, f4, quickLines, show List.range 4 = [0,1,2,3] from rfl, show List.range 5 = [0,1,2,3,4] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    show (2:Nat)^0 = 1 from rfl, show (2:Nat)^1 = 2 from rfl, show (2:Nat)^2 = 4 from rfl, show (2:Nat)^3 = 8 from rfl, show (2:Nat)^4 = 16 from rfl]

noncomputable def accQ (ms : List Nat) (v : Nat) : Bool :=
  force (ms[0]?.getD 0) fun a => force (ms[1]?.getD 0) fun b => force (ms[2]?.getD 0) fun c => force (ms[3]?.getD 0) fun d => force (ms[4]?.getD 0) fun e =>
    scanQ (lineQ a b c d e) v 0
theorem accQ_ok {ms : List Nat} {v : Nat} (h : accQ ms v = true) : EFLK8ColourFast.accepts ms v = true := by
  simp only [accQ, force_eq, line_eq] at h
  exact scanQ_ok _ _ _ h
noncomputable def validQ (rows : List (List Nat × Nat)) : Bool :=
  List.rec true (fun e _ r => Bool.rec false r (accQ e.1 e.2)) rows
theorem valid_quick : ∀ {rows : List (List Nat × Nat)}, validQ rows = true → valid rows = true
  | [], _ => rfl
  | e :: rows, h => by
    obtain ⟨a, b⟩ := both h
    rw [valid, List.all_cons, Bool.and_eq_true]
    exact ⟨accQ_ok a, valid_quick b⟩
end EFLK8Targets.Quick

