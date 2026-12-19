module
public import EFL13.M33Three.PackedInk
public import EFL13.Quick.PopCount
/-!
# Rijen, kolommen en plannen van de tientallen-tabellen met getallen

Vervangt in `fastRow`, `inkPlanes` en `valid` de verzamelingen door maskers.
-/
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset EFLQuick EFLMask
namespace Quick

/-! ## Rijen -/
/-- hoogstens een gemeenschappelijk punt -/
noncomputable def few (z : Nat) : Bool := Nat.beq (Nat.land z (Nat.sub z 1)) 0
private theorem few_scan : upTo (fun a => upTo (fun b => (fun z => Bool.rec (Bool.rec true false (Nat.ble (pc z) 1)) (Nat.ble (pc z) 1) (few z))
    (Nat.add (Nat.mul 64 a) b)) 64) 128 = true := by decide +kernel
theorem few_iff {z : Nat} (h : z < 8192) : few z = true ↔ pc z ≤ 1 := by
  have e := upTo_iff _ _ (upTo_iff _ _ few_scan (z/64) (by omega)) (z%64) (by omega)
  change (fun z => (Bool.rec (Bool.rec true false (Nat.ble (pc z) 1)) (Nat.ble (pc z) 1) (few z) : Bool)) (64*(z/64)+z%64) = true at e
  rw [Nat.div_add_mod] at e
  change (Bool.rec (Bool.rec true false (Nat.ble (pc z) 1)) (Nat.ble (pc z) 1) (few z) : Bool) = true at e
  cases f : few z with
  | true => rw [f] at e; exact ⟨fun _ => Nat.le_of_ble_eq_true e, fun _ => rfl⟩
  | false =>
    rw [f] at e
    have := not_rec e
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    rw [Nat.ble_eq_true_of_le h] at this; cases this

noncomputable def avail (a b : Planes) (z : Nat) : Nat :=
  Bool.rec (Nat.land (Nat.land a.live b.live) (Nat.lor (Nat.lor (Nat.lor (Nat.xor a.c0 b.c0) (Nat.xor a.c1 b.c1)) (Nat.xor a.c2 b.c2)) (Nat.xor a.c3 b.c3)))
    (Nat.land a.live b.live) (Nat.beq z 0)
noncomputable def cellN (x : Nat) (a : Planes) (y : Nat) (b : Planes) : Nat :=
  (fun z => Bool.rec 0 (Nat.add (avail a b z) 1) (few z)) (Nat.land x y)
noncomputable def walk (w f x : Nat) (a : Planes) (xs : List Nat) : List Planes → Nat → Bool :=
  List.rec (fun _ _ => true) (fun y _ r cs v => List.rec false (fun b cs' _ =>
    Bool.rec false (r cs' (Nat.shiftRight v w)) (Nat.beq (Nat.land v f) (cellN x a y b))) cs) xs

theorem walk_ok {w f x : Nat} {a : Planes} : ∀ xs cs v, walk w f x a xs cs v = true →
    ∀ j < xs.length, ∃ b, cs[j]? = some b ∧ (v >>> (w*j)) &&& f = cellN x a xs[j]! b
  | [], _, _, _ => by intro j hj; simp at hj
  | _ :: _, [], _, h => by cases h
  | y :: xs, b :: cs, v, h => by
    obtain ⟨p, q⟩ := and_rec h
    intro j hj
    cases j with
    | zero => exact ⟨b, by simp, by simpa using Nat.eq_of_beq_eq_true p⟩
    | succ j =>
      obtain ⟨b', e, t⟩ := walk_ok xs cs _ q j (by simpa using hj)
      refine ⟨b', by simpa using e, ?_⟩
      have t : ((v >>> w) >>> (w*j)) &&& f = _ := t
      rw [← Nat.shiftRight_add, show w + w*j = w*(j+1) by rw [Nat.mul_succ, Nat.add_comm]] at t
      simpa using t

theorem avail_eq (a b : Planes) (z : Nat) : avail a b z = available a b (z == 0) := by
  unfold avail available
  cases z with
  | zero => rfl
  | succ n => rfl

theorem inter_card {x y : Nat} (hx : x < 8192) : (line x ∩ line y).card ≤ 1 ↔ few (x &&& y) = true := by
  have lt : x &&& y < 8192 := Nat.lt_of_le_of_lt Nat.and_le_left hx
  rw [few_iff lt, ← card_decode lt, decode_land]
  exact Iff.rfl
end Quick

noncomputable def quickRow (xs : Array Nat) (cols : Array Planes) (m : Matrix) (i : Nat) : Bool :=
  Bool.rec false (Quick.walk m.width (Nat.sub (Nat.pow 2 m.width) 1) xs[i]! cols[i]! xs.toList cols.toList m.rows[i]!) (Nat.ble xs[i]! 8191)

theorem fastRow_of_quick {xs : Array Nat} {cols : Array Planes} {m : Matrix} {i : Nat} (h : quickRow xs cols m i = true) :
    fastRow xs cols m i = true := by
  obtain ⟨p, q⟩ := and_rec h
  have hx : xs[i]! < 8192 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true p)
  apply List.all_eq_true.mpr
  intro j hj
  have hj := List.mem_range.mp hj
  obtain ⟨b, e, t⟩ := Quick.walk_ok _ _ _ q j (by simpa using hj)
  have eb : cols[j]! = b := by rw [getElem!_def, ← Array.getElem?_toList, e]
  have ex : xs.toList[j]! = xs[j]! := by rw [getElem!_def, getElem!_def, ← Array.getElem?_toList]
  rw [ex, ← eb] at t
  have t : (m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1) = Quick.cellN xs[i]! cols[i]! xs[j]! cols[j]! := t
  simp only [entry, t, fastCell, Quick.inter_card hx]
  change (if (Bool.rec 0 (Quick.avail cols[i]! cols[j]! (xs[i]! &&& xs[j]!) + 1) (Quick.few (xs[i]! &&& xs[j]!)) : Nat) = 0 then none else
    some ((Bool.rec 0 (Quick.avail cols[i]! cols[j]! (xs[i]! &&& xs[j]!) + 1) (Quick.few (xs[i]! &&& xs[j]!)) : Nat) - 1)) == _
  cases Quick.few (xs[i]! &&& xs[j]!) with
  | false => simp
  | true => simp [Quick.avail_eq]

theorem fastRows_of_quick {xs : Array Nat} {cols : Array Planes} {m : Matrix} {l : List Nat}
    (h : allL (quickRow xs cols m) l = true) : l.all (fastRow xs cols m) = true :=
  List.all_eq_true.mpr fun i hi => fastRow_of_quick ((allL_iff _ _).mp h i hi)

/-! ## Kolommen -/
noncomputable def Quick.col (p : Nat → Nat) (i : Nat) (ink : List Ink) : Nat :=
  List.rec 0 (fun t _ r => Nat.add (Nat.mul 2 r) (p (Nat.land (Nat.shiftRight t.2 (Nat.mul 4 i)) 15))) ink
noncomputable def Quick.bit (k v : Nat) : Nat := Nat.land (Nat.shiftRight v k) 1
noncomputable def quickInk (c : Planes) (ink : List Ink) (i : Nat) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Nat.beq c.c3 (Quick.col (Quick.bit 3) i ink)) (Nat.beq c.c2 (Quick.col (Quick.bit 2) i ink)))
    (Nat.beq c.c1 (Quick.col (Quick.bit 1) i ink))) (Nat.beq c.c0 (Quick.col (Quick.bit 0) i ink)))
    (Nat.beq c.live (Quick.col (fun v => Bool.rec 0 1 (Nat.ble v 12)) i ink))

theorem Quick.col_eq {p : Nat → Nat} {q : Nat → Bool} (h : ∀ v, p v = (q v).toNat) (i : Nat) (ink : List Ink) :
    Quick.col p i ink = pack (fun t => q (nibble t.2 i)) ink := by
  induction ink with
  | nil => rfl
  | cons t l ih =>
    change 2 * Quick.col p i l + p (nibble t.2 i) = Nat.bit _ _
    rw [ih, h, Nat.bit_val]

theorem inkPlanes_of_quick {c : Planes} {ink : List Ink} {i : Nat} (h : quickInk c ink i = true) : c = inkPlanes ink i := by
  obtain ⟨h0, h⟩ := and_rec h
  obtain ⟨h1, h⟩ := and_rec h
  obtain ⟨h2, h⟩ := and_rec h
  obtain ⟨h3, h4⟩ := and_rec h
  have b (k v : Nat) : Quick.bit k v = (v.testBit k).toNat := by
    change (v >>> k) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2^k) with h | h <;> simp [h]
  have v (v : Nat) : (Bool.rec 0 1 (Nat.ble v 12) : Nat) = (decide (v < 13)).toNat := by
    by_cases h : v < 13
    · rw [Nat.ble_eq_true_of_le (by omega)]; simp [h]
    · rw [show Nat.ble v 12 = false from by
        cases q : Nat.ble v 12 with
        | false => rfl
        | true => have := Nat.le_of_ble_eq_true q; omega]
      simp [h]
  cases c
  simp only [inkPlanes, Planes.mk.injEq]
  exact ⟨(Nat.eq_of_beq_eq_true h0).trans (Quick.col_eq v i ink), (Nat.eq_of_beq_eq_true h1).trans (Quick.col_eq (b 0) i ink),
    (Nat.eq_of_beq_eq_true h2).trans (Quick.col_eq (b 1) i ink), (Nat.eq_of_beq_eq_true h3).trans (Quick.col_eq (b 2) i ink),
    (Nat.eq_of_beq_eq_true h4).trans (Quick.col_eq (b 3) i ink)⟩

/-! ## Plannen -/
namespace Quick
def pairLit : List Nat := [3, 5, 9, 17, 33, 65, 129, 257, 513, 1025, 2049, 4097, 6, 10, 18, 34, 66, 130, 258, 514, 1026, 2050, 4098,
  12, 20, 36, 68, 132, 260, 516, 1028, 2052, 4100, 24, 40, 72, 136, 264, 520, 1032, 2056, 4104, 48, 80, 144, 272, 528, 1040, 2064, 4112,
  96, 160, 288, 544, 1056, 2080, 4128, 192, 320, 576, 1088, 2112, 4160, 384, 640, 1152, 2176, 4224, 768, 1280, 2304, 4352,
  1536, 2560, 4608, 3072, 5120, 6144]
theorem pairs_lit : MaskCompletion.pairs = pairLit := by decide +kernel
/-- de kern met alle paren die er niet in liggen, als verzameling van maskers -/
noncomputable def full (core : List Nat) : Nat :=
  List.rec (bag core) (fun m _ r => Bool.rec r (Nat.lor (Nat.pow 2 m) r)
    (allL (fun l => Bool.rec true false (Nat.beq (Nat.land m l) m)) core)) pairLit
noncomputable def group (b : List Entry) (c : Nat) : List Nat :=
  List.rec [] (fun r _ t => Bool.rec t (r.1 :: t) (Nat.beq r.2.val c)) b
noncomputable def pick (gs : List (List Nat)) : Nat → List Nat :=
  List.rec (fun _ => []) (fun g _ r c => Nat.rec g (fun c' _ => r c') c) gs
noncomputable def fits (t : Nat) (g : List Nat) : Bool :=
  allL (fun r => Bool.rec (Nat.beq (Nat.land r t) r) true (Nat.beq (Nat.land r t) 0)) g
noncomputable def paints (gs : List (List Nat)) (xs : List Nat) : List Nat → Bool :=
  List.rec (fun _ => true) (fun t _ r ps => List.rec true (fun c ps' _ =>
    Bool.rec false (r ps') (Bool.rec true (fits t (pick gs c)) (Nat.ble c 12))) ps) xs

theorem full_iff (core : List Nat) (m : Nat) : has (full core) m = true ↔ m ∈ MaskCompletion.filled core := by
  rw [MaskCompletion.filled, pairs_lit]
  have gen : ∀ l : List Nat, has (List.rec (bag core) (fun m _ r => Bool.rec r (Nat.lor (Nat.pow 2 m) r)
      (allL (fun l => Bool.rec true false (Nat.beq (Nat.land m l) m)) core)) l : Nat) m = true ↔
      m ∈ core ++ l.filter (fun m => core.all (fun l => m &&& l != m)) := by
    intro l
    induction l with
    | nil => simpa using bag_iff core m
    | cons a l ih =>
      have e : allL (fun l => Bool.rec true false (Nat.beq (Nat.land a l) a)) core = core.all (fun l => a &&& l != a) := by
        rw [Bool.eq_iff_iff, allL_iff, List.all_eq_true]
        refine forall₂_congr fun x _ => ?_
        change (Bool.rec true false (Nat.beq (a &&& x) a) : Bool) = true ↔ _
        rw [bne_iff_ne]
        constructor
        · intro h q; rw [q, Nat.beq_refl] at h; cases h
        · intro h
          cases q : Nat.beq (a &&& x) a with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true q) h
      change has (Bool.rec _ (Nat.lor (Nat.pow 2 a) _) (allL _ core) : Nat) m = true ↔ _
      rw [e, List.filter_cons]
      cases core.all (fun l => a &&& l != a) with
      | false => simpa using ih
      | true =>
        have o (x y : Nat) : has (2^x ||| y) m = true ↔ m = x ∨ has y m = true := by
          rw [has_iff, has_iff, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
        refine (o a _).trans ((or_congr Iff.rfl ih).trans ?_)
        simp only [ite_true, List.mem_append, List.mem_cons]
        tauto
  exact gen pairLit

theorem group_iff (b : List Entry) (c m : Nat) : m ∈ group b c ↔ ∃ r ∈ b, r.2.val = c ∧ r.1 = m := by
  induction b with
  | nil => simp [group]
  | cons r b ih =>
    have e : group (r :: b) c = if r.2.val = c then r.1 :: group b c else group b c := by
      change (Bool.rec (group b c) (r.1 :: group b c) (Nat.beq r.2.val c) : List Nat) = _
      by_cases h : r.2.val = c
      · rw [h, Nat.beq_refl, ite_eq_left rfl]
      · rw [ite_eq_right h, show Nat.beq r.2.val c = false from by
          cases q : Nat.beq r.2.val c with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true q) h]
    rw [e]
    by_cases h : r.2.val = c
    · rw [ite_eq_left h, List.mem_cons, ih]; simp [h, eq_comm]
    · rw [ite_eq_right h, ih]; simp [h]

theorem pick_eq : ∀ (gs : List (List Nat)) c, pick gs c = (gs[c]?).getD []
  | [], _ => by simp [pick]
  | _ :: _, 0 => by simp [pick]
  | _ :: gs, c+1 => (pick_eq gs c).trans (by simp)

theorem paints_ok {gs : List (List Nat)} : ∀ xs ps, paints gs xs ps = true →
    ∀ i < xs.length, (ps[i]?).getD 13 < 13 → fits xs[i]! (pick gs ((ps[i]?).getD 13)) = true
  | [], _, _ => by intro i hi; simp at hi
  | _ :: _, [], _ => by intro i _ h; simp at h
  | t :: xs, c :: ps, h => by
    obtain ⟨p, q⟩ := and_rec h
    intro i hi lt
    cases i with
    | zero =>
      have lt : c < 13 := by simpa using lt
      rw [Nat.ble_eq_true_of_le (by omega)] at p
      simpa using p
    | succ i => simpa using paints_ok xs ps q i (by simpa using hi) (by simpa using lt)
end Quick

noncomputable def quickValid (core xs : List Nat) (p : Plan) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false
    (Quick.paints (List.map (Quick.group p.base) [0,1,2,3,4,5,6,7,8,9,10,11,12]) xs p.paint.toList)
    (lay (List.map (fun r : Entry => (r.1, r.2.val)) p.base) 0))
    (Nat.beq (bag (List.map Prod.fst p.base)) (Quick.full core)))
    (allL (fun r : Entry => Bool.rec false (Nat.ble r.1 8191) (Nat.ble 2 (pc r.1))) p.base)

theorem valid_of_quick {core : List Nat} {xs : Array Nat} {p : Plan} (h : quickValid core xs.toList p = true) : valid core xs p = true := by
  obtain ⟨h1, h⟩ := and_rec h
  obtain ⟨h2, h⟩ := and_rec h
  obtain ⟨h3, h4⟩ := and_rec h
  rw [allL_iff] at h1
  have sz (r : Entry) (hr : r ∈ p.base) : r.1 < 8192 ∧ 2 ≤ pc r.1 := by
    obtain ⟨a, b⟩ := and_rec (h1 r hr)
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true b), Nat.le_of_ble_eq_true a⟩
  have pw := (lay_ok _ (by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (sz a ha).1) 0 h3).2
  rw [List.pairwise_map] at pw
  have same : (p.base.map Prod.fst).toFinset = (MaskCompletion.filled core).toFinset := by
    ext m
    rw [List.mem_toFinset, List.mem_toFinset, ← bag_iff, ← Quick.full_iff, Nat.eq_of_beq_eq_true h2]
  have corr : correct p.base = true := by
    refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun t ht => ?_
    by_cases q : r = t
    · simp [q]
    · by_cases e : r.2 = t.2
      · have := pw_mem (R := fun r t : Entry => r.2.val = t.2.val → r.1 &&& t.1 = 0)
          (fun a b f g => by rw [Nat.and_comm]; exact f g.symm) pw r hr t ht q (congrArg Fin.val e)
        simp [this]
      · simp [e]
  have batch : batchOK core ⟨p.base, []⟩ = true := by
    simp only [batchOK, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨corr, same⟩, List.all_eq_true.mpr fun r hr => decide_eq_true ?_⟩, by simp⟩
    have := card_decode (sz r hr).1
    have e : (line r.1).card = (decode 13 r.1).card := rfl
    rw [e, this]; exact (sz r hr).2
  rw [valid, batch, Bool.true_and]
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi := List.mem_range.mp hi
  split
  · rename_i lt
    have ch : chosen p i = (p.paint.toList[i]?).getD 13 := by rw [chosen, Array.getElem?_toList]
    have t := Quick.paints_ok _ _ h4 i (by simpa using hi) (ch ▸ lt)
    rw [← ch, Quick.pick_eq] at t
    have ex : xs.toList[i]! = xs[i]! := by rw [getElem!_def, getElem!_def, ← Array.getElem?_toList]
    have g : ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat)[chosen p i]? = some (chosen p i) := by
      have all : ∀ c : Fin 13, ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List Nat)[c.val]? = some c.val := by decide
      exact all ⟨_, lt⟩
    rw [List.getElem?_map, g, ex] at t
    have t := (allL_iff _ _).mp t
    refine List.all_eq_true.mpr fun r hr => ?_
    by_cases e : r.2 = ⟨chosen p i, lt⟩
    · have := t r.1 ((Quick.group_iff _ _ _).mpr ⟨r, hr, congrArg Fin.val e, rfl⟩)
      rcases or_rec this with q | q
      · have q : r.1 &&& xs[i]! = 0 := Nat.eq_of_beq_eq_true q
        simp [q]
      · have q : r.1 &&& xs[i]! = r.1 := Nat.eq_of_beq_eq_true q
        simp [q]
    · simp [e]
  · rfl

theorem valids_of_quick {core : List Nat} {xs : Array Nat} {l : List Plan}
    (h : allL (quickValid core xs.toList) l = true) : l.all (valid core xs) = true :=
  List.all_eq_true.mpr fun p hp => valid_of_quick ((allL_iff _ _).mp h p hp)
end EFL13M33Three.Triangle.Packed
