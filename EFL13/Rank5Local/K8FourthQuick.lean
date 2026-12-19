module
public import EFL13.Rank5Local.K8Inverse
public import EFL13.LaneWords
/-!
# Snelle versie van `readsInv` en `allowed`

De vaste rijen worden een keer uitgepakt en een tabel geeft direct het masker van elke verplaatste lijn.
-/
@[expose] public section
/-! Snelle versie van `readsInv` en `allowed`. -/
namespace EFLK8Fourth.Quick
open EFLLanes EFLK8Transport EFLK8Reference EFLK8Sparse EFLK8Address EFLK8Rows EFLK8Fourth

theorem both {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by cases b <;> simp_all
theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases e : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-- per paar hoekpunten het bitmasker van de lijn -/
noncomputable def edge (v : Nat) (q : Nat × Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x1800000040000001000000020000000200000001000000004080000000000001200000008000000100000001000000008000000020400000020000000000001040000000800000008000000040000000101000000080000004000000000001004000000040000000200000000802000000100000008000000400000000001000200000001000000004002000000100000008000000400000020000000001000008000000020001000000080000004000000200000010000000800000001000000100000400000020000001000000080000004000000200000010000001 (Nat.mul 28 (Nat.add (Nat.mul 8 (Nat.land (Nat.shiftRight v q.1) 7)) (Nat.land (Nat.shiftRight v q.2) 7)))) 268435455
noncomputable def endL (j : Nat) : Nat := Nat.mul 3 (Nat.land (Nat.shiftRight 16228739186702991736438784 (Nat.mul 3 j)) 7)
noncomputable def endR (j : Nat) : Nat := Nat.mul 3 (Nat.land (Nat.shiftRight 19304294816645836863133905 (Nat.mul 3 j)) 7)
theorem table_ok : ∀ t u : Fin 8, Nat.land (Nat.shiftRight 0x1800000040000001000000020000000200000001000000004080000000000001200000008000000100000001000000008000000020400000020000000000001040000000800000008000000040000000101000000080000004000000000001004000000040000000200000000802000000100000008000000400000000001000200000001000000004002000000100000008000000400000020000000001000008000000020001000000080000004000000200000010000000800000001000000100000400000020000001000000080000004000000200000010000001 (Nat.mul 28 (Nat.add (Nat.mul 8 t.val) u.val))) 268435455 = 2^(rank t u).val := by decide +kernel
theorem ends_ok : ∀ i : Idx, endL i.val = 3*(endpoint 16228739186702991736438784 i).val ∧ endR i.val = 3*(endpoint 19304294816645836863133905 i).val := by decide +kernel
theorem edge_ok (v : Nat) (i : Idx) : edge v (endL i.val, endR i.val) = 2^(quickEdge v i).val := by
  have h (x : Fin 8) : Nat.land (Nat.shiftRight v (3*x.val)) 7 = (vertexAt v x).val := Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [edge, (ends_ok i).1, (ends_ok i).2, h, h]
  exact table_ok _ _

noncomputable def slots {α : Type} (n : Nat) : Nat → (List (Nat × Nat) → α) → α :=
  Nat.rec (fun _ K => K []) (fun _ r b K => force (Nat.land b 31) fun k => Bool.rec
    (force (Nat.mod (Nat.pred k) 28) fun j => force (endL j) fun x => force (endR j) fun y => r (Nat.shiftRight b 5) fun l => K ((x,y) :: l))
    (r (Nat.shiftRight b 5) K) (Nat.beq k 0)) n
noncomputable def image (v : Nat) (l : List (Nat × Nat)) : Nat := List.rec 0 (fun q _ r => Nat.lor (edge v q) r) l
theorem slots_succ {α : Type} (n b : Nat) (K : List (Nat × Nat) → α) : slots (n+1) b K = force (Nat.land b 31) fun k => (Bool.rec
    (force (Nat.mod (Nat.pred k) 28) fun j => force (endL j) fun x => force (endR j) fun y => slots n (Nat.shiftRight b 5) fun l => K ((x,y) :: l))
    (slots n (Nat.shiftRight b 5) K) (Nat.beq k 0) : α) := rfl
theorem slots_ok : ∀ (n : Nat) (b : Nat), ∃ l : List (Nat × Nat), (∀ {α : Type} (K : List (Nat × Nat) → α), slots n b K = K l) ∧
    ∀ v, image v l = word (quickEdge v) n b
  | 0, _ => ⟨[], fun _ => rfl, fun _ => rfl⟩
  | n+1, b => by
    obtain ⟨l, h1, h2⟩ := slots_ok n (b >>> 5)
    have m : Nat.land b 31 = b % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
    by_cases z : b % 32 = 0
    · refine ⟨l, fun K => ?_, fun v => ?_⟩
      · rw [slots_succ, force_eq, m, z]; exact h1 K
      · rw [h2, word]; simp [z]
    · refine ⟨(endL ((b%32-1)%28), endR ((b%32-1)%28)) :: l, fun K => ?_, fun v => ?_⟩
      · rw [slots_succ, force_eq, m, beq_dec, decide_eq_false z]
        simp only [force_eq]
        exact h1 _
      · change Nat.lor (edge v (endL ((b%32-1)%28), endR ((b%32-1)%28))) (image v l) = _
        rw [h2, word]
        simp only [z, ite_false]
        exact congrArg (· ||| word (quickEdge v) n (b >>> 5)) (edge_ok v (Fin.ofNat 28 (b%32-1)))

/-- beide veldcodes zijn elkaars inverse -/
noncomputable def inv (bits top : Nat) (f g : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec true (fun i _ r => Bool.rec false r (Nat.beq (Nat.land (Nat.shiftRight g (Nat.mul bits (Nat.land (Nat.shiftRight f i.2) top))) top) i.1)) l
theorem inv_ok (bits f g : Nat) : ∀ n, inv bits (2^bits-1) f g (((List.range n).map fun i => (i, bits*i)).reverse) = true →
    below (fun i => field bits g (field bits f i) == i) n = true
  | 0, _ => rfl
  | n+1, h => by
    rw [List.range_succ, List.map_append, List.reverse_append] at h
    obtain ⟨a, b⟩ := both (h : (Bool.rec false (inv bits (2^bits-1) f g (((List.range n).map fun i => (i, bits*i)).reverse))
      (Nat.beq (Nat.land (Nat.shiftRight g (Nat.mul bits (Nat.land (Nat.shiftRight f (bits*n)) (2^bits-1)))) (2^bits-1)) n) : Bool) = true)
    rw [below, Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr ?_, inv_ok bits f g n b⟩
    have a := Nat.eq_of_beq_eq_true a
    have e (c i : Nat) : Nat.land (Nat.shiftRight c (Nat.mul bits i)) (2^bits-1) = field bits c i := Nat.and_two_pow_sub_one_eq_mod _ bits
    have e' : Nat.land (Nat.shiftRight f (bits*n)) (2^bits-1) = field bits f n := e f n
    rw [e', e] at a; exact a

noncomputable def digQ (t s i : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 28 (Nat.land (Nat.shiftRight s i) 3))) 268435455
theorem dig_ok (t s : Nat) (i : Fin 4) : digQ t s (2*i.val) = digit t (anchorAt s i).val := by
  have a : Nat.land (Nat.shiftRight s (2*i.val)) 3 = (anchorAt s i).val := Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [digQ, a]; exact Nat.and_two_pow_sub_one_eq_mod _ 28

noncomputable def one (a b c : List (Nat × Nat)) (find : Nat → Nat) (z : Nat) : Bool :=
  force (Nat.land (Nat.shiftRight z 36) 16777215) fun v => force (Nat.land (Nat.shiftRight z 60) 255) fun s => force (find (Nat.land (Nat.shiftRight z 20) 65535)) fun t =>
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (inv 3 7 v (Nat.shiftRight z 68) [(7,21),(6,18),(5,15),(4,12),(3,9),(2,6),(1,3),(0,0)])
    (inv 2 3 s (Nat.shiftRight z 92) [(3,6),(2,4),(1,2),(0,0)]))
    (slots 4 (Nat.land z 1048575) fun l => Nat.beq (image v l) (digQ t s 6)))
    (Nat.beq (image v c) (digQ t s 4))) (Nat.beq (image v b) (digQ t s 2))) (Nat.beq (image v a) (digQ t s 0))
noncomputable def allQ (a b c : Nat) (find : Nat → Nat) (zs : List Nat) : Bool :=
  slots 4 a fun a => slots 4 b fun b => slots 4 c fun c => List.rec true (fun z _ r => Bool.rec false r (one a b c find z)) zs
theorem all_quick {a b c : Nat} {find : Nat → Nat} {zs : List Nat} (h : allQ a b c find zs = true) : zs.all (readsInv a b c find) = true := by
  obtain ⟨la, a1, a2⟩ := slots_ok 4 a
  obtain ⟨lb, b1, b2⟩ := slots_ok 4 b
  obtain ⟨lc, c1, c2⟩ := slots_ok 4 c
  rw [allQ, a1, b1, c1] at h
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨p, q⟩ := both h
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih q⟩
    obtain ⟨ld, d1, d2⟩ := slots_ok 4 (Nat.land z 1048575)
    simp only [one, force_eq, d1] at p
    obtain ⟨p0, p⟩ := both p
    obtain ⟨p1, p⟩ := both p
    obtain ⟨p2, p⟩ := both p
    obtain ⟨p3, p⟩ := both p
    obtain ⟨p4, p5⟩ := both p
    have ev : Nat.land (Nat.shiftRight z 36) 16777215 = vertexCode z := Nat.and_two_pow_sub_one_eq_mod _ 24
    have es : Nat.land (Nat.shiftRight z 60) 255 = anchorCode z := Nat.and_two_pow_sub_one_eq_mod _ 8
    have ea : Nat.land (Nat.shiftRight z 20) 65535 = address z := Nat.and_two_pow_sub_one_eq_mod _ 16
    have el : Nat.land z 1048575 = lastCode z := Nat.and_two_pow_sub_one_eq_mod _ 20
    rw [ev] at p0 p1 p2 p3 p5
    rw [es] at p0 p1 p2 p3 p4
    rw [ea] at p0 p1 p2 p3
    rw [a2] at p0; rw [b2] at p1; rw [c2] at p2; rw [d2, el] at p3
    have g0 := dig_ok (find (address z)) (anchorCode z) 0
    have g1 := dig_ok (find (address z)) (anchorCode z) 1
    have g2 := dig_ok (find (address z)) (anchorCode z) 2
    have g3 := dig_ok (find (address z)) (anchorCode z) 3
    simp only [readsInv, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨inv_ok 3 _ _ 8 p5, inv_ok 2 _ _ 4 p4⟩, (Nat.eq_of_beq_eq_true p0).trans g0⟩, (Nat.eq_of_beq_eq_true p1).trans g1⟩,
      (Nat.eq_of_beq_eq_true p2).trans g2⟩, (Nat.eq_of_beq_eq_true p3).trans g3⟩

/-! De volledige lijst van mogelijke vierde rijen. -/
noncomputable def idw (n : Nat) : Nat → Nat := Nat.rec (fun _ => 0) (fun _ r b => force (Nat.land b 31) fun k =>
  Bool.rec (Nat.lor (Nat.pow 2 (Nat.mod (Nat.pred k) 28)) (r (Nat.shiftRight b 5))) (r (Nat.shiftRight b 5)) (Nat.beq k 0)) n
theorem idw_eq : ∀ n b, idw n b = word id n b
  | 0, _ => rfl
  | n+1, b => by
    have m : Nat.land b 31 = b % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
    change (force (Nat.land b 31) fun k => (Bool.rec (Nat.lor (Nat.pow 2 (Nat.mod (Nat.pred k) 28)) (idw n (b >>> 5))) (idw n (b >>> 5)) (Nat.beq k 0) : Nat)) = _
    rw [force_eq, m, beq_dec, idw_eq n, word]
    by_cases z : b % 32 = 0
    · simp [z]
    · rw [decide_eq_false z]; simp only [z, ite_false]; rfl
noncomputable def keyQ (z : Nat) : Nat := idw 4 (Nat.land z 1048575)
theorem key_eq : key = keyQ := by
  funext z; rw [keyQ, idw_eq, key]
  have el : Nat.land z 1048575 = lastCode z := Nat.and_two_pow_sub_one_eq_mod _ 20
  rw [el]
noncomputable def sieve (occ low : Nat) (l : List (Nat × Nat)) : List Nat → Bool :=
  List.rec (fun ks => List.rec true (fun _ _ _ => false) ks) (fun e _ r ks => Bool.rec (r ks)
    (Bool.rec (r ks) (List.rec false (fun k ks' _ => Bool.rec false (r ks') (Nat.beq e.1 k)) ks) (Nat.ble low e.2)) (Nat.beq (Nat.land occ e.1) 0)) l
theorem sieve_ok (occ low : Nat) : ∀ (l : List (Nat × Nat)) (ks : List Nat), sieve occ low l ks = true →
    (l.filter (fun m => decide (low ≤ m.2) && (occ &&& m.1 == 0))).map Prod.fst = ks
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | e :: l, ks, h => by
    change (Bool.rec (sieve occ low l ks) (Bool.rec (sieve occ low l ks) (List.rec false (fun k ks' _ => Bool.rec false (sieve occ low l ks') (Nat.beq e.1 k)) ks)
      (Nat.ble low e.2)) (Nat.beq (occ &&& e.1) 0) : Bool) = true at h
    rw [List.filter_cons]
    have b : Nat.ble low e.2 = decide (low ≤ e.2) := by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
    rw [beq_dec, b] at h
    by_cases p : occ &&& e.1 = 0
    · rw [decide_eq_true p] at h
      by_cases q : low ≤ e.2
      · rw [decide_eq_true q] at h
        cases ks with
        | nil => cases h
        | cons k ks =>
          obtain ⟨x, y⟩ := both h
          simp only [p, q, decide_true, beq_self_eq_true, Bool.and_self, ite_true, List.map_cons]
          rw [sieve_ok occ low l ks y, Nat.eq_of_beq_eq_true x]
      · rw [decide_eq_false q] at h
        simp only [q, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact sieve_ok occ low l ks h
    · rw [decide_eq_false p] at h
      have : (occ &&& e.1 == 0) = false := by simpa using p
      simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
      exact sieve_ok occ low l ks h
theorem cover_quick {occ low : Nat} {ks : List Nat} (h : (force occ fun occ => sieve occ low atlas ks) = true) : allowed occ low = ks := by
  rw [force_eq] at h; exact sieve_ok occ low atlas ks h
end EFLK8Fourth.Quick

