module
public import EFL13.M33Three.QuadNineCheck6
public import EFL13.M33Three.QuadNineShortCheck
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Bitwise
/-!
# Snelle controle van de QuadNine-certificaten

`OK` (zes en vijf cellen) wordt hier gecontroleerd met kale bewerkingen op getallen in plaats van
met `Finset` en `Fin`. Een cel (punt `x`, kleur `k`) is bit `16*k+x`; de vier borden staan naast
elkaar in stroken van 144 bits. `sound6` en `soundShort` leveren de bestaande stellingen op.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.FastPal
open Finset LL
open Fork7
open Stripe3 (edges allowed)
abbrev E := ℕ × ℕ

/-! ## De gegevens zoals de macro ze opschrijft -/
def col : List E → ℕ → Shade
  | [], _ => 0
  | e :: l, a => if a == e.1 then Fin.ofNat 9 e.2 else col l a
def mk (e : E) : Cell := (Fin.ofNat 13 e.1, Fin.ofNat 9 e.2)
def bd : List E → Board
  | [] => ∅
  | [c] => {mk c}
  | c :: d :: l => insert (mk c) (bd (d :: l))
def boards (l0 l1 l2 l3 : List E) : Fin 4 → Board := fun i =>
  if i = 0 then bd l0 else if i = 1 then bd l1 else if i = 2 then bd l2 else if i = 3 then bd l3 else ∅

/-! ## De controle -/
section
variable {Y : Type}
noncomputable def both (a b : Bool) : Bool := Bool.rec false b a
noncomputable def allB (p : Y → Bool) (l : List Y) : Bool := List.rec true (fun a _ r => Bool.rec false r (p a)) l
noncomputable def anyB (p : Y → Bool) (l : List Y) : Bool := List.rec false (fun a _ r => Bool.rec r true (p a)) l
noncomputable def orB (g : Y → ℕ) (l : List Y) : ℕ := List.rec 0 (fun a _ r => Nat.lor (g a) r) l
noncomputable def disj (g : Y → ℕ) (l : List Y) : ℕ → Bool :=
  List.rec (fun _ => true) (fun a _ r acc => Bool.rec false (r (Nat.lor acc (g a))) (Nat.beq (Nat.land acc (g a)) 0)) l
noncomputable def pairsB (p : Y → Y → Bool) (l : List Y) : Bool :=
  List.rec true (fun a t r => Bool.rec false r (allB (p a) t)) l
end
noncomputable def ink (e : E) : ℕ := Nat.shiftLeft e.1 (Nat.mul 16 e.2)
noncomputable def cell (e : E) : ℕ := Nat.pow 2 (Nat.add (Nat.mul 16 e.2) e.1)
noncomputable def line (e : E) : ℕ := Nat.lor (Nat.pow 2 e.1) (Nat.pow 2 (Nat.add 16 e.2))
noncomputable def pack4 (a b c d : ℕ) : ℕ :=
  Nat.lor a (Nat.shiftLeft (Nat.lor b (Nat.shiftLeft (Nat.lor c (Nat.shiftLeft d 144)) 144)) 144)
def Rep : ℕ := 3774020011796819013664492576785644160145439064640449224293325033842942322522802581373562234855314640872780520729627517194649653380739318073816222706979372364638845992961
def Qm : ℕ := 5667336854782945572978278592388463089824077636200342885049434404176614756180148064826812139202341358856585152361649197535707631976959
def full4 : ℕ := 123665200736552267030251260509823595017565669005266531715401808889620244267098526712283801117370167260518596792641380648004386209118014350246631339209310222266329280685277183
def high4 : ℕ := 123665200736552267030251260509823595017565680095945308198661247203276980839433340458032599943872877729079074633374758691346978825188736859720914815892582945650277491463421952
noncomputable def surv (w : ℕ) (e : E) : ℕ :=
  Nat.xor w (Nat.land w (Nat.lor (Nat.mul e.1 3774020011796819013664492576785644160145439064640449224293325033842942322522802581373562234855314640872780520729627517194649653380739318073816222706979372364638845992961) (Nat.shiftLeft 5667336854782945572978278592388463089824077636200342885049434404176614756180148064826812139202341358856585152361649197535707631976959 (Nat.mul 16 e.2))))
noncomputable def lanes (v : ℕ) : Bool := Nat.beq (Nat.land (Nat.add v 123665200736552267030251260509823595017565669005266531715401808889620244267098526712283801117370167260518596792641380648004386209118014350246631339209310222266329280685277183) 123665200736552267030251260509823595017565680095945308198661247203276980839433340458032599943872877729079074633374758691346978825188736859720914815892582945650277491463421952) 123665200736552267030251260509823595017565680095945308198661247203276980839433340458032599943872877729079074633374758691346978825188736859720914815892582945650277491463421952
noncomputable def low (v : ℕ) : ℕ := Nat.land v (Nat.pred v)
noncomputable def three (v : ℕ) : Bool := Bool.rec true false (Nat.beq (low (low v)) 0)
noncomputable def inB (B : List E) (a b : ℕ) : Bool :=
  anyB (fun e => Bool.rec (both (Nat.beq e.1 b) (Nat.beq e.2 a)) (Nat.beq e.2 b) (Nat.beq e.1 a)) B
noncomputable def pairOK (B : List E) (w : ℕ) (e f : E) : Bool :=
  Bool.rec true (Bool.rec (Bool.rec (inB B e.1 f.1) true (lanes (Nat.land (surv w e) (surv w f))))
    (inB B e.1 f.1) (Nat.beq e.2 f.2)) (Nat.beq (Nat.land e.1 f.1) 0)
noncomputable def split (roots : List ℕ) : List E → (List E → Bool) → Bool :=
  List.rec (fun L k => k L) (fun r _ ih L k => List.rec false (fun e l _ => Bool.rec false (ih l k) (Nat.beq r e.1)) L) roots
noncomputable def cov (roots ps : List ℕ) : List E → Bool :=
  List.rec (fun _ => true) (fun p _ ih N =>
    List.rec (both (anyB (fun r => Nat.beq (Nat.land p r) p) roots) (ih []))
      (fun e l _ => Bool.rec (both (anyB (fun r => Nat.beq (Nat.land p r) p) roots) (ih (e :: l))) (ih l) (Nat.beq p e.1)) N) ps
def pairs36 : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384]
noncomputable def cells (size : ℕ) (l : List E) : Bool :=
  both (allB (fun e => both (Nat.ble e.1 8) (Nat.ble e.2 7)) l) (both (disj line l 0) (Nat.ble size l.length))
noncomputable def body (roots : List ℕ) (B : List E) (last : Bool) (w : ℕ) (N : List E) : Bool :=
  both (cov roots pairs36 N) (both (allB (fun e => both (Nat.ble e.2 7)
    (Bool.rec true (allB (fun s => three (Nat.land (Nat.shiftRight (surv w e) s) 22300745198530623141535718272648361505980415)) [0,144,288,432]) last)) N)
    (pairsB (pairOK B w) N))
noncomputable def quick (size : ℕ) (last : Bool) (roots : List ℕ) (B L l0 l1 l2 l3 : List E) : Bool :=
  both (allB (fun e => Nat.ble e.2 8) L) (both (disj ink L 0)
    (both (both (cells size l0) (both (cells size l1) (both (cells size l2) (cells size l3))))
      (both (disj (fun x => x) [orB cell l0,orB cell l1,orB cell l2,orB cell l3] 0)
        (both (allB (fun m => Nat.beq (Nat.land m (orB ink L)) 0) [orB cell l0,orB cell l1,orB cell l2,orB cell l3])
          (split roots L (body roots B last (pack4 (orB cell l0) (orB cell l1) (orB cell l2) (orB cell l3))))))))

/-! ## Bewijs -/
section
variable {Y : Type}
theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> simp [both]
theorem allB_iff (p : Y → Bool) (l : List Y) : allB p l = true ↔ ∀ y ∈ l, p y = true := by
  induction l with
  | nil => simp [allB]
  | cons a l ih =>
    change both (p a) (allB p l) = true ↔ _
    rw [both_iff, ih]; simp
theorem anyB_iff (p : Y → Bool) (l : List Y) : anyB p l = true ↔ ∃ y ∈ l, p y = true := by
  induction l with
  | nil => simp [anyB]
  | cons a l ih =>
    change (Bool.rec (anyB p l) true (p a) : Bool) = true ↔ _
    cases h : p a <;> simp [h, ih]
theorem pairsB_iff (p : Y → Y → Bool) (l : List Y) : pairsB p l = true ↔ l.Pairwise (fun a b => p a b = true) := by
  induction l with
  | nil => simp [pairsB]
  | cons a l ih =>
    change both (allB (p a) l) (pairsB p l) = true ↔ _
    rw [both_iff, ih, allB_iff, List.pairwise_cons]
theorem disj_pw {g : Y → ℕ} {l : List Y} {acc : ℕ} (h : disj g l acc = true) :
    (∀ y ∈ l, acc &&& g y = 0) ∧ l.Pairwise (fun a b => g a &&& g b = 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    change both (Nat.beq (acc &&& g a) 0) (disj g l (acc ||| g a)) = true at h
    obtain ⟨x, y⟩ := both_iff.mp h
    obtain ⟨u, v⟩ := ih y
    have key (b) (hb : b ∈ l) (j : ℕ) : (acc.testBit j || (g a).testBit j) = true → (g b).testBit j = false := by
      intro t
      have := congrArg (fun n : ℕ => n.testBit j) (u b hb)
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, t, Bool.true_and] at this
      exact this
    refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, v⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.eq_of_beq_eq_true x
      · apply Nat.eq_of_testBit_eq; intro j
        have := key b hb j
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases e : acc.testBit j <;> simp_all
    · apply Nat.eq_of_testBit_eq; intro j
      have := key b hb j
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases e : (g a).testBit j <;> simp_all
theorem bit_orB (g : Y → ℕ) (l : List Y) (j : ℕ) : (orB g l).testBit j = true ↔ ∃ y ∈ l, (g y).testBit j = true := by
  induction l with
  | nil => simp [orB]
  | cons a l ih =>
    change (g a ||| orB g l).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp
theorem pw_of {R : Y → Y → Prop} {l : List Y} (h : l.Pairwise R) {a b : Y} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨u, v⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with p | p <;> rcases List.mem_cons.mp hb with q | q
    · exact absurd (p.trans q.symm) ne
    · subst p; exact .inl (u _ q)
    · subst q; exact .inr (u _ p)
    · exact ih v p q
end

theorem bit_cell (e : E) (j : ℕ) : (cell e).testBit j = true ↔ 16*e.2+e.1 = j := by
  change (2^(16*e.2+e.1)).testBit j = true ↔ _
  rw [Nat.testBit_two_pow]; simp
theorem bit_ink (e : E) (x : ℕ) : (ink e).testBit (16*e.2+x) = e.1.testBit x := by
  change (e.1 <<< (16*e.2)).testBit _ = _
  rw [Nat.testBit_shiftLeft]; simp

theorem mem_bd : ∀ (l : List E) (z : Cell), z ∈ bd l ↔ ∃ c ∈ l, z = mk c
  | [], z => by simp [bd]
  | [c], z => by simp [bd]
  | c :: d :: l, z => by rw [bd, Finset.mem_insert, mem_bd (d :: l) z]; simp

theorem card_bd : ∀ l : List E, l.Pairwise (fun a b => mk a ≠ mk b) → (bd l).card = l.length
  | [], _ => by simp [bd]
  | [c], _ => by simp [bd]
  | c :: d :: l, h => by
    obtain ⟨u, v⟩ := List.pairwise_cons.mp h
    rw [bd, Finset.card_insert_of_notMem, card_bd (d :: l) v]; · rfl
    intro m
    obtain ⟨e, he, eq⟩ := (mem_bd _ _).mp m
    exact u e he eq

/-- de inhoud van `cells` -/
structure Cells (size : ℕ) (l : List E) : Prop where
  small : ∀ e ∈ l, e.1 ≤ 8 ∧ e.2 ≤ 7
  apart : ∀ e ∈ l, ∀ f ∈ l, e.1 = f.1 ∨ e.2 = f.2 → e = f
  card : size ≤ (bd l).card

theorem line_hit {e f : E} (h : e.1 = f.1 ∨ e.2 = f.2) : line e &&& line f ≠ 0 := by
  have b (e : E) (j : ℕ) : (line e).testBit j = true ↔ e.1 = j ∨ 16+e.2 = j := by
    change (2^e.1 ||| 2^(16+e.2)).testBit j = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]; simp
  intro z
  have clash (j : ℕ) (p : (line e).testBit j = true) (q : (line f).testBit j = true) : False := by
    have := congrArg (fun n : ℕ => n.testBit j) z
    simp [Nat.testBit_and, p, q] at this
  rcases h with h | h
  · exact clash e.1 ((b _ _).mpr (.inl rfl)) ((b _ _).mpr (.inl h.symm))
  · exact clash (16+e.2) ((b _ _).mpr (.inr rfl)) ((b _ _).mpr (.inr (by rw [h])))

theorem mk_inj {e f : E} (he : e.1 ≤ 8 ∧ e.2 ≤ 7) (hf : f.1 ≤ 8 ∧ f.2 ≤ 7) (h : mk e = mk f) : e = f := by
  have a := congrArg (fun z : Cell => z.1.val) h
  have b := congrArg (fun z : Cell => z.2.val) h
  simp only [mk, Fin.ofNat] at a b
  exact Prod.ext (by omega) (by omega)

theorem cells_of {size : ℕ} {l : List E} (h : cells size l = true) : Cells size l := by
  obtain ⟨h1, h⟩ := both_iff.mp h
  obtain ⟨h2, h3⟩ := both_iff.mp h
  rw [allB_iff] at h1
  have s : ∀ e ∈ l, e.1 ≤ 8 ∧ e.2 ≤ 7 := fun e he => by
    obtain ⟨a, b⟩ := both_iff.mp (h1 e he)
    exact ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
  have pw := (disj_pw h2).2
  refine ⟨s, fun e he f hf eq => ?_, ?_⟩
  · by_contra ne
    rcases pw_of pw he hf ne with t | t
    · exact line_hit eq t
    · exact line_hit (eq.imp Eq.symm Eq.symm) t
  · rw [card_bd l]
    · exact Nat.le_of_ble_eq_true h3
    · have : l.Pairwise (fun a b => a ∈ l ∧ b ∈ l ∧ line a &&& line b = 0) :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
          ⟨List.getElem_mem hi, List.getElem_mem hj, List.pairwise_iff_getElem.mp pw i j hi hj hij⟩
      refine this.imp ?_
      intro a b t e
      exact line_hit (.inl (by rw [mk_inj (s a t.1) (s b t.2.1) e])) t.2.2

/-! kleuren -/
theorem col_mem : ∀ (L : List E) (a : ℕ), a ∈ L.map Prod.fst → ∃ e ∈ L, e.1 = a ∧ col L a = Fin.ofNat 9 e.2
  | [], a, h => by simp at h
  | e :: l, a, h => by
    by_cases q : a = e.1
    · exact ⟨e, by simp, q.symm, by simp [col, q]⟩
    · have : a ∈ l.map Prod.fst := by
        rw [List.map_cons, List.mem_cons] at h; exact h.resolve_left q
      obtain ⟨f, hf, u, v⟩ := col_mem l a this
      exact ⟨f, by simp [hf], u, by simp [col, q, v]⟩
theorem col_skip : ∀ (A N : List E) (a : ℕ), a ∉ A.map Prod.fst → col (A ++ N) a = col N a
  | [], N, a, _ => rfl
  | e :: A, N, a, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, col]
    simp [h.1, col_skip A N a h.2]

theorem split_of {k : List E → Bool} : ∀ {roots : List ℕ} {L : List E}, split roots L k = true →
    ∃ A N, L = A ++ N ∧ A.map Prod.fst = roots ∧ k N = true
  | [], L, h => ⟨[], L, rfl, rfl, h⟩
  | r :: rs, [], h => by cases h
  | r :: rs, e :: l, h => by
    change both (Nat.beq r e.1) (split rs l k) = true at h
    obtain ⟨u, v⟩ := both_iff.mp h
    obtain ⟨A, N, p, q, s⟩ := split_of v
    exact ⟨e :: A, N, by rw [p]; rfl, by rw [List.map_cons, q, Nat.eq_of_beq_eq_true u], s⟩

theorem cov_of {roots : List ℕ} : ∀ {ps : List ℕ} {N : List E}, cov roots ps N = true →
    ∀ p ∈ ps, (∃ e ∈ N, e.1 = p) ∨ (∃ r ∈ roots, p &&& r = p)
  | [], _, _, p, hp => by simp at hp
  | q :: ps, [], h, p, hp => by
    change both (anyB (fun r => Nat.beq (q &&& r) q) roots) (cov roots ps []) = true at h
    obtain ⟨u, v⟩ := both_iff.mp h
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨r, hr, t⟩ := (anyB_iff _ _).mp u
      exact .inr ⟨r, hr, Nat.eq_of_beq_eq_true t⟩
    · exact cov_of v p hp
  | q :: ps, e :: l, h, p, hp => by
    change (Bool.rec (both (anyB (fun r => Nat.beq (q &&& r) q) roots) (cov roots ps (e :: l))) (cov roots ps l) (Nat.beq q e.1) : Bool) = true at h
    cases t : Nat.beq q e.1 with
    | true =>
      rw [t] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl ⟨e, by simp, (Nat.eq_of_beq_eq_true t).symm⟩
      · rcases cov_of (ps := ps) (N := l) h p hp with ⟨f, hf, x⟩ | x
        · exact .inl ⟨f, by simp [hf], x⟩
        · exact .inr x
    | false =>
      rw [t] at h
      obtain ⟨u, v⟩ := both_iff.mp h
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨r, hr, t⟩ := (anyB_iff _ _).mp u
        exact .inr ⟨r, hr, Nat.eq_of_beq_eq_true t⟩
      · exact cov_of v p hp

theorem gen36 : EFLOuter.gen [] 9 2 511 = pairs36 := by decide +kernel
theorem pairs_small : ∀ p ∈ pairs36, p < 512 := by decide

/-! stroken -/
def R : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^16 * R n + 1
theorem rep_R : 3774020011796819013664492576785644160145439064640449224293325033842942322522802581373562234855314640872780520729627517194649653380739318073816222706979372364638845992961 = R 36 := by decide +kernel
theorem bit_rep {a : ℕ} (ha : a < 2^16) : ∀ n j x, j < n → x < 16 → (a * R n).testBit (16*j+x) = a.testBit x := by
  intro n
  induction n with
  | zero => intro j x h; omega
  | succ n ih =>
    intro j x hj hx
    rw [show a * R (n+1) = 2^16 * (a * R n) + a by rw [R]; ring, Nat.testBit_two_pow_mul_add _ ha]
    cases j with
    | zero => simp [hx]
    | succ j =>
      rw [ite_eq_right (by omega), show 16*(j+1)+x-16 = 16*j+x by omega]
      exact ih j x (by omega) hx
theorem bit_Qm : ∀ i < 4, ∀ k < 8, ∀ x < 9,
    (Nat.shiftLeft 5667336854782945572978278592388463089824077636200342885049434404176614756180148064826812139202341358856585152361649197535707631976959 (Nat.mul 16 k)).testBit (144*i+(16*k+x)) = true := by decide +kernel

theorem surv_bit {w : ℕ} {e : E} {j : ℕ} (h : (surv w e).testBit j = true) : w.testBit j = true := by
  change (w ^^^ (w &&& _)).testBit j = true at h
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases t : w.testBit j <;> simp_all
theorem surv_free {w : ℕ} {e : E} (he : e.1 < 512) {i k x : ℕ} (hi : i < 4) (hk : k < 8) (hx : x < 9)
    (h : (surv w e).testBit (144*i+(16*k+x)) = true) : e.1.testBit x = false ∧ k ≠ e.2 := by
  have hw := surv_bit h
  change (w ^^^ (w &&& ((e.1 * 3774020011796819013664492576785644160145439064640449224293325033842942322522802581373562234855314640872780520729627517194649653380739318073816222706979372364638845992961) ||| (Nat.shiftLeft 5667336854782945572978278592388463089824077636200342885049434404176614756180148064826812139202341358856585152361649197535707631976959 (Nat.mul 16 e.2))))).testBit _ = true at h
  rw [Nat.testBit_xor, Nat.testBit_and, hw, Nat.testBit_or, Bool.true_and, Bool.true_xor, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨p, q⟩ := h
  constructor
  · rw [rep_R, show 144*i+(16*k+x) = 16*(9*i+k)+x by ring, bit_rep (by omega) 36 _ x (by omega) (by omega)] at p
    exact p
  · rintro rfl
    rw [bit_Qm i hi _ hk x hx] at q; cases q

theorem mod_small {v t : ℕ} (h : v.testBit t = false) : v % 2^(t+1) < 2^t := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have : v / 2^t % 2 = 0 := by have := of_decide_eq_false h; omega
  rw [Nat.mod_pow_succ, this, Nat.mul_zero, Nat.add_zero]
  exact Nat.mod_lt _ (Nat.two_pow_pos t)

theorem lane_zero {v M s : ℕ} (hz : v / 2^s % 2^144 = 0) (hs : v % 2^s + M % 2^s < 2^s) (hM : M / 2^s % 2^144 = 2^143 - 1) :
    (v + M).testBit (s+143) = false := by
  have e : (v + M) / 2^s = v / 2^s + M / 2^s := by
    rw [Nat.add_div (Nat.two_pow_pos s), ite_eq_right (by omega)]; rfl
  have t : (v + M).testBit (s+143) = ((v + M) / 2^s).testBit 143 := by rw [Nat.testBit_div_two_pow, Nat.add_comm s 143]
  rw [t, e, Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_false
  generalize v / 2^s = a at *
  generalize M / 2^s = b at *
  omega

theorem lanes_of {v : ℕ} (top : ∀ i < 4, v.testBit (144*i+143) = false) (h : lanes v = true) :
    ∀ i < 4, ∃ j < 144, v.testBit (144*i+j) = true := by
  intro i hi
  by_contra no
  have zero : v / 2^(144*i) % 2^144 = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
    by_cases q : j < 144
    · have := fun t => no ⟨j, q, t⟩
      simp only [Nat.add_comm (144*i)] at this ⊢
      simp [Bool.eq_false_iff.mpr this]
    · simp [q]
  have eq : (v + full4) &&& high4 = high4 := Nat.eq_of_beq_eq_true h
  have bit : (v + full4).testBit (144*i+143) = true := by
    have g := congrArg (fun n : ℕ => n.testBit (144*i+143)) eq
    have hb : high4.testBit (144*i+143) = true := by
      have : ∀ i < 4, high4.testBit (144*i+143) = true := by decide +kernel
      exact this i hi
    simpa only [Nat.testBit_and, hb, Bool.and_true] using g
  have low : v % 2^(144*i) + full4 % 2^(144*i) < 2^(144*i) := by
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · simp [Nat.mod_one]
    · obtain ⟨t, rfl⟩ : ∃ t, i = t+1 := ⟨i-1, by omega⟩
      have a := mod_small (top t (by omega))
      have b : full4 % 2^(144*t+143+1) < 2^(144*t+143) := by
        have : ∀ t < 3, full4 % 2^(144*t+143+1) < 2^(144*t+143) := by decide +kernel
        exact this t (by omega)
      have c : 2^(144*t+143+1) = 2 * 2^(144*t+143) := by rw [Nat.pow_succ]; ring
      rw [show 144*(t+1) = 144*t+143+1 by ring]
      omega
  have mid : full4 / 2^(144*i) % 2^144 = 2^143 - 1 := by
    have : ∀ i < 4, full4 / 2^(144*i) % 2^144 = 2^143 - 1 := by decide +kernel
    exact this i hi
  rw [lane_zero zero low mid] at bit
  cases bit

/-! minstens drie bits -/
theorem low_bit {v j : ℕ} (h : (low v).testBit j = true) : v.testBit j = true := by
  change (v &&& (v-1)).testBit j = true at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
theorem low_drop {v : ℕ} (h : v ≠ 0) : ∃ j, v.testBit j = true ∧ (low v).testBit j = false := by
  by_contra no
  have : low v = v := by
    apply Nat.eq_of_testBit_eq; intro j
    cases t : v.testBit j with
    | true =>
      by_contra q
      exact no ⟨j, t, by simpa using q⟩
    | false =>
      by_contra q
      rw [low_bit (by simpa using q)] at t; cases t
  have le : low v ≤ v - 1 := Nat.and_le_right
  omega
theorem three_of {v : ℕ} (h : three v = true) : ∃ a b c, v.testBit a = true ∧ v.testBit b = true ∧ v.testBit c = true ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have n2 : low (low v) ≠ 0 := by
    intro z
    unfold three at h
    rw [z] at h; cases h
  have n1 : low v ≠ 0 := by intro z; rw [z] at n2; exact n2 rfl
  have n0 : v ≠ 0 := by rintro rfl; exact n1 rfl
  obtain ⟨a, a1, a2⟩ := low_drop n0
  obtain ⟨b, b1, b2⟩ := low_drop n1
  obtain ⟨c, c1, _⟩ := low_drop n2
  have c3 := low_bit c1
  refine ⟨a, b, c, a1, low_bit b1, low_bit c3, ?_, ?_, ?_⟩
  · rintro rfl; rw [b1] at a2; cases a2
  · rintro rfl; rw [c3] at a2; cases a2
  · rintro rfl; rw [c1] at b2; cases b2

/-! de vier borden -/
def sel {Y : Type} (a b c d : Y) (i : Fin 4) : Y := if i = 0 then a else if i = 1 then b else if i = 2 then c else d
theorem boards_sel (a b c d : List E) (i : Fin 4) : boards a b c d i = bd (sel a b c d i) := by
  fin_cases i <;> rfl
theorem bit_low4 {m r j : ℕ} (hm : m < 2^144) : (Nat.lor m (Nat.shiftLeft r 144)).testBit j =
    if j < 144 then m.testBit j else r.testBit (j-144) := by
  change (m ||| (r <<< 144)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split
  · rename_i h
    simp [show ¬ j ≥ 144 by omega]
  · rename_i h
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show j ≥ 144 by omega]
theorem bit_pack {a b c d : ℕ} (ha : a < 2^144) (hb : b < 2^144) (hc : c < 2^144) (i : Fin 4) {j : ℕ} (hj : j < 144) :
    (pack4 a b c d).testBit (144*i.val+j) = (sel a b c d i).testBit j := by
  unfold pack4
  fin_cases i
  · simp only [bit_low4 ha]; simp [hj, sel]
  · simp only [bit_low4 ha, bit_low4 hb]; simp [hj, sel]
  · simp only [bit_low4 ha, bit_low4 hb, bit_low4 hc]
    simp [sel, show ¬ 144*2+j < 144 by omega, show ¬ 144*2+j-144 < 144 by omega, show 144*2+j-144-144 = j by omega, hj]
  · simp only [bit_low4 ha, bit_low4 hb, bit_low4 hc]
    simp [sel, show ¬ 144*3+j < 144 by omega, show ¬ 144*3+j-144 < 144 by omega, show ¬ 144*3+j-144-144 < 144 by omega, show 144*3+j-144-144-144 = j by omega]

theorem board_bits {size : ℕ} {l : List E} (h : Cells size l) {j : ℕ} (t : (orB cell l).testBit j = true) :
    ∃ e ∈ l, 16*e.2+e.1 = j ∧ e.1 ≤ 8 ∧ e.2 ≤ 7 := by
  obtain ⟨e, he, b⟩ := (bit_orB _ _ _).mp t
  exact ⟨e, he, (bit_cell _ _).mp b, h.small e he⟩
theorem board_lt {size : ℕ} {l : List E} (h : Cells size l) : orB cell l < 2^144 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_contra t
  obtain ⟨e, _, q, a, b⟩ := board_bits h (by simpa using t)
  omega

section main
variable {size : ℕ} {last : Bool} {roots : List ℕ} {B L l0 l1 l2 l3 : List E}
theorem core (h : quick size last roots B L l0 l1 l2 l3 = true) :
    ((∀ a ∈ edges roots, ∀ b ∈ edges roots, a ≠ b → col L a = col L b → (a &&& b) = 0) ∧
    (∀ a ∈ edges roots, a ∉ roots → col L a ≠ 8 ∧
      ∀ b ∈ edges roots, b ∉ roots → a ≠ b → a &&& b = 0 →
        (a,b) ∈ B ∨ (b,a) ∈ B ∨ (col L a ≠ col L b ∧ ∀ i, ∃ z ∈ boards l0 l1 l2 l3 i,
          a.testBit z.1.val ≠ true ∧ b.testBit z.1.val ≠ true ∧ z.2 ≠ col L a ∧ z.2 ≠ col L b)) ∧
    (∀ i, ∀ z ∈ boards l0 l1 l2 l3 i, z.1 ∈ firstNine ∧ z.2 ≠ 8 ∧
      ∀ m ∈ edges roots, m.testBit z.1.val = true → col L m ≠ z.2) ∧
    (∀ i, ∀ v ∈ boards l0 l1 l2 l3 i, ∀ w ∈ boards l0 l1 l2 l3 i, v.1 = w.1 ∨ v.2 = w.2 → v = w) ∧
    (∀ i j, ∀ v ∈ boards l0 l1 l2 l3 i, v ∈ boards l0 l1 l2 l3 j → i = j) ∧
    (∀ i, size ≤ (boards l0 l1 l2 l3 i).card)) ∧
    (last = true → ∀ a ∈ edges roots, a ∉ roots → ∀ i,
      3 ≤ ((boards l0 l1 l2 l3 i).filter (fun z => a.testBit z.1.val ≠ true ∧ z.2 ≠ col L a)).card) := by
  obtain ⟨h1, h⟩ := both_iff.mp h
  obtain ⟨h2, h⟩ := both_iff.mp h
  obtain ⟨h3, h⟩ := both_iff.mp h
  obtain ⟨h4, h⟩ := both_iff.mp h
  obtain ⟨h5, h⟩ := both_iff.mp h
  obtain ⟨A, N, eqL, eqR, h⟩ := split_of h
  obtain ⟨h6, h⟩ := both_iff.mp h
  obtain ⟨h7, h8⟩ := both_iff.mp h
  obtain ⟨c0, h3⟩ := both_iff.mp h3
  obtain ⟨c1, h3⟩ := both_iff.mp h3
  obtain ⟨c2, c3⟩ := both_iff.mp h3
  have hc : ∀ i, Cells size (sel l0 l1 l2 l3 i) := by
    intro i; fin_cases i
    · exact cells_of c0
    · exact cells_of c1
    · exact cells_of c2
    · exact cells_of c3
  have mk_sel (i : Fin 4) : sel (orB cell l0) (orB cell l1) (orB cell l2) (orB cell l3) i = orB cell (sel l0 l1 l2 l3 i) := by
    fin_cases i <;> rfl
  rw [allB_iff] at h1 h5 h7
  rw [pairsB_iff] at h8
  have pwL := (disj_pw h2).2
  set w := pack4 (orB cell l0) (orB cell l1) (orB cell l2) (orB cell l3) with hw
  have wbit (i : Fin 4) {j : ℕ} (hj : j < 144) : w.testBit (144*i.val+j) = (orB cell (sel l0 l1 l2 l3 i)).testBit j := by
    rw [← mk_sel]
    exact bit_pack (board_lt (hc 0)) (board_lt (hc 1)) (board_lt (hc 2)) i hj
  have free (i : Fin 4) : (orB cell (sel l0 l1 l2 l3 i)) &&& orB ink L = 0 := by
    have : ∀ i : Fin 4, orB cell (sel l0 l1 l2 l3 i) ∈ [orB cell l0,orB cell l1,orB cell l2,orB cell l3] := by
      intro i; fin_cases i <;> simp [sel]
    exact Nat.eq_of_beq_eq_true (h5 _ (this i))
  -- lijnen
  have pair_of (a) (ha : a ∈ edges roots) (na : a ∉ roots) : a < 512 ∧ ∃ e ∈ N, e.1 = a ∧ e.2 ≤ 7 ∧ col L a = Fin.ofNat 9 e.2 := by
    have g := (List.mem_append.mp ha).resolve_left na
    obtain ⟨g, al⟩ := List.mem_filter.mp g
    rw [gen36] at g
    refine ⟨pairs_small a g, ?_⟩
    rcases cov_of h6 a g with ⟨e, he, rfl⟩ | ⟨r, hr, q⟩
    · obtain ⟨f, hf, p, q⟩ := col_mem N e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
      refine ⟨f, hf, p, Nat.le_of_ble_eq_true (both_iff.mp (h7 f hf)).1, ?_⟩
      rw [eqL, col_skip A N e.1 (by rw [eqR]; exact na), q]
    · have := List.all_eq_true.mp al r hr
      simp [q] at this
  have any_of (a) (ha : a ∈ edges roots) : ∃ e ∈ L, e.1 = a ∧ e.2 ≤ 8 ∧ col L a = Fin.ofNat 9 e.2 := by
    have : a ∈ L.map Prod.fst := by
      rw [eqL, List.map_append, List.mem_append]
      by_cases na : a ∈ roots
      · left; rw [eqR]; exact na
      · obtain ⟨_, e, he, q, _⟩ := pair_of a ha na
        exact .inr (List.mem_map.mpr ⟨e, he, q⟩)
    obtain ⟨e, he, p, q⟩ := col_mem L a this
    exact ⟨e, he, p, Nat.le_of_ble_eq_true (h1 e he), q⟩
  have val {m n : ℕ} (hm : m ≤ 8) (hn : n ≤ 8) (h : (Fin.ofNat 9 m : Shade) = Fin.ofNat 9 n) : m = n := by
    have := congrArg Fin.val h
    simp only [Fin.ofNat] at this
    omega
  have zcell (i : Fin 4) (z) : z ∈ boards l0 l1 l2 l3 i ↔ ∃ e ∈ sel l0 l1 l2 l3 i, z = mk e := by
    rw [boards_sel, mem_bd]
  have x13 {e : E} (he : e.1 ≤ 8) : (mk e).1.val = e.1 := by simp only [mk, Fin.ofNat]; omega
  -- een bit in de overlevende cellen geeft een cel
  have cellOf (e) (he : e.1 < 512) (k8 : e.2 ≤ 7) (i : Fin 4) {j} (hj : j < 144) (t : (surv w e).testBit (144*i.val+j) = true) :
      ∃ c ∈ sel l0 l1 l2 l3 i, 16*c.2+c.1 = j ∧ c.1 ≤ 8 ∧ c.2 ≤ 7 ∧ e.1.testBit c.1 = false ∧ c.2 ≠ e.2 := by
    have t' := surv_bit t
    rw [wbit i hj] at t'
    obtain ⟨c, hcm, rfl, p, q⟩ := board_bits (hc i) t'
    obtain ⟨u, v⟩ := surv_free he i.isLt (by omega) (by omega) t
    exact ⟨c, hcm, rfl, p, q, u, v⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb ne eq
    obtain ⟨e, he, rfl, e8, ce⟩ := any_of a ha
    obtain ⟨f, hf, rfl, f8, cf⟩ := any_of b hb
    rw [ce, cf] at eq
    have k := val e8 f8 eq
    have z : ink e &&& ink f = 0 := by
      rcases pw_of pwL he hf (fun q => ne (by rw [q])) with t | t
      · exact t
      · rw [Nat.and_comm]; exact t
    apply Nat.eq_of_testBit_eq; intro x
    have := congrArg (fun n : ℕ => n.testBit (16*e.2+x)) z
    simp only [Nat.testBit_and, bit_ink e] at this
    rw [k, bit_ink f, Nat.zero_testBit] at this
    rw [Nat.testBit_and, Nat.zero_testBit]; exact this
  · intro a ha na
    obtain ⟨a5, e, he, rfl, e7, ce⟩ := pair_of a ha na
    refine ⟨?_, ?_⟩
    · rw [ce]; intro q
      have := val (n := 8) (by omega) (by omega) q
      omega
    intro b hb nb ne dis
    obtain ⟨b5, f, hf, rfl, f7, cf⟩ := pair_of b hb nb
    have inBs {u v : ℕ} (h : inB B u v = true) : (u,v) ∈ B ∨ (v,u) ∈ B := by
      obtain ⟨c, hcB, t⟩ := (anyB_iff _ _).mp h
      cases q : Nat.beq c.1 u with
      | true =>
        rw [q] at t
        left; rw [← Nat.eq_of_beq_eq_true q, ← Nat.eq_of_beq_eq_true t]; exact hcB
      | false =>
        rw [q] at t
        obtain ⟨x, y⟩ := both_iff.mp t
        right; rw [← Nat.eq_of_beq_eq_true x, ← Nat.eq_of_beq_eq_true y]; exact hcB
    have key : ∀ e f : E, e.1 < 512 → f.1 < 512 → e.2 ≤ 7 → f.2 ≤ 7 → e.1 &&& f.1 = 0 → pairOK B w e f = true →
        ((e.1,f.1) ∈ B ∨ (f.1,e.1) ∈ B) ∨ (e.2 ≠ f.2 ∧ ∀ i : Fin 4, ∃ c ∈ sel l0 l1 l2 l3 i, c.1 ≤ 8 ∧ c.2 ≤ 7 ∧
          e.1.testBit c.1 = false ∧ f.1.testBit c.1 = false ∧ c.2 ≠ e.2 ∧ c.2 ≠ f.2) := by
      intro e f e5 f5 e7 f7 dis h
      have d : Nat.beq (Nat.land e.1 f.1) 0 = true := by
        rw [show Nat.land e.1 f.1 = 0 from dis]; rfl
      unfold pairOK at h
      rw [d] at h
      cases q : Nat.beq e.2 f.2 with
      | true => rw [q] at h; exact .inl (inBs h)
      | false =>
        rw [q] at h
        have ne : e.2 ≠ f.2 := by intro z; rw [z, Nat.beq_refl] at q; cases q
        cases g : lanes (Nat.land (surv w e) (surv w f)) with
        | false => rw [g] at h; exact .inl (inBs h)
        | true =>
          refine .inr ⟨ne, fun i => ?_⟩
          have top : ∀ i < 4, (Nat.land (surv w e) (surv w f)).testBit (144*i+143) = false := by
            intro i hi
            by_contra t
            have t := (Bool.and_eq_true_iff.mp ((Nat.testBit_and _ _ _).symm.trans (by simpa using t))).1
            obtain ⟨c, _, q, p, r, _⟩ := cellOf e e5 e7 ⟨i, hi⟩ (by omega) t
            omega
          obtain ⟨j, hj, t⟩ := lanes_of top g i.val i.isLt
          obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp ((Nat.testBit_and _ _ _).symm.trans t)
          obtain ⟨c, hcm, pc, c8, c7, u1, u2⟩ := cellOf e e5 e7 i hj t1
          obtain ⟨c', _, pc', c8', c7', v1, v2⟩ := cellOf f f5 f7 i hj t2
          have q1 : c'.1 = c.1 := by omega
          have q2 : c'.2 = c.2 := by omega
          rw [q1] at v1; rw [q2] at v2
          exact ⟨c, hcm, c8, c7, u1, v1, u2, v2⟩
    have fin {e f : E} (e7 : e.2 ≤ 7) (f7 : f.2 ≤ 7) (h : (e.2 ≠ f.2 ∧ ∀ i : Fin 4, ∃ c ∈ sel l0 l1 l2 l3 i, c.1 ≤ 8 ∧ c.2 ≤ 7 ∧
          e.1.testBit c.1 = false ∧ f.1.testBit c.1 = false ∧ c.2 ≠ e.2 ∧ c.2 ≠ f.2)) :
        (Fin.ofNat 9 e.2 : Shade) ≠ Fin.ofNat 9 f.2 ∧ ∀ i, ∃ z ∈ boards l0 l1 l2 l3 i,
          e.1.testBit z.1.val ≠ true ∧ f.1.testBit z.1.val ≠ true ∧ z.2 ≠ Fin.ofNat 9 e.2 ∧ z.2 ≠ Fin.ofNat 9 f.2 := by
      refine ⟨fun q => h.1 (val (by omega) (by omega) q), fun i => ?_⟩
      obtain ⟨c, hcm, c8, c7, p1, p2, p3, p4⟩ := h.2 i
      refine ⟨mk c, (zcell i _).mpr ⟨c, hcm, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [x13 c8, p1]; simp
      · rw [x13 c8, p2]; simp
      · exact fun q => p3 (val (by omega) (by omega) q)
      · exact fun q => p4 (val (by omega) (by omega) q)
    rw [ce, cf]
    rcases pw_of h8 he hf (fun q => ne (by rw [q])) with t | t
    · rcases key e f a5 b5 e7 f7 dis t with (g | g) | g
      · exact .inl g
      · exact .inr (.inl g)
      · exact .inr (.inr (fin e7 f7 g))
    · rcases key f e b5 a5 f7 e7 (by rw [Nat.and_comm]; exact dis) t with (g | g) | g
      · exact .inr (.inl g)
      · exact .inl g
      · refine .inr (.inr (fin e7 f7 ⟨g.1.symm, fun i => ?_⟩))
        obtain ⟨c, hcm, c8, c7, p1, p2, p3, p4⟩ := g.2 i
        exact ⟨c, hcm, c8, c7, p2, p1, p4, p3⟩
  · intro i z hz
    obtain ⟨c, hcm, rfl⟩ := (zcell i z).mp hz
    obtain ⟨c8, c7⟩ := (hc i).small c hcm
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨⟨c.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rw [x13 c8]; rfl
    · intro q
      have := val (n := 8) (by omega) (by omega) q
      omega
    · intro m hm t q
      obtain ⟨e, he, rfl, e8, ce⟩ := any_of m hm
      rw [ce] at q
      have k := val e8 (by omega) q
      rw [x13 c8] at t
      have := congrArg (fun n : ℕ => n.testBit (16*c.2+c.1)) (free i)
      rw [Nat.zero_testBit] at this
      simp only [Nat.testBit_and] at this
      rw [(bit_orB _ _ _).mpr ⟨c, hcm, (bit_cell _ _).mpr rfl⟩,
        (bit_orB _ _ _).mpr ⟨e, he, by rw [← k, bit_ink]; exact t⟩] at this
      cases this
  · intro i v hv u hu eq
    obtain ⟨c, hcm, rfl⟩ := (zcell i v).mp hv
    obtain ⟨d, hd, rfl⟩ := (zcell i u).mp hu
    obtain ⟨c8, c7⟩ := (hc i).small c hcm
    obtain ⟨d8, d7⟩ := (hc i).small d hd
    rw [(hc i).apart c hcm d hd]
    rcases eq with q | q
    · left
      have := congrArg Fin.val q
      rwa [x13 c8, x13 d8] at this
    · exact .inr (val (by omega) (by omega) q)
  · intro i j v hv hu
    obtain ⟨c, hcm, rfl⟩ := (zcell i _).mp hv
    obtain ⟨d, hd, q⟩ := (zcell j _).mp hu
    obtain rfl := mk_inj ((hc i).small c hcm) ((hc j).small d hd) q
    by_contra ne
    have pw := (disj_pw h4).2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at pw
    have z : orB cell (sel l0 l1 l2 l3 i) &&& orB cell (sel l0 l1 l2 l3 j) = 0 := by
      obtain ⟨⟨p1, p2, p3⟩, ⟨p4, p5⟩, p6, _⟩ := pw
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl ne
        | assumption
        | (rw [Nat.and_comm]; assumption)
    have := congrArg (fun n : ℕ => n.testBit (16*c.2+c.1)) z
    rw [Nat.zero_testBit] at this
    simp only [Nat.testBit_and] at this
    rw [(bit_orB _ _ _).mpr ⟨c, hcm, (bit_cell _ _).mpr rfl⟩, (bit_orB _ _ _).mpr ⟨c, hd, (bit_cell _ _).mpr rfl⟩] at this
    cases this
  · intro i
    rw [boards_sel]; exact (hc i).card
  · intro hl a ha na i
    subst hl
    obtain ⟨a5, e, he, rfl, e7, ce⟩ := pair_of a ha na
    have h := (both_iff.mp (h7 e he)).2
    have h := (allB_iff _ _).mp h (144*i.val) (by fin_cases i <;> simp)
    obtain ⟨p, q, r, hp, hq, hr, n1, n2, n3⟩ := three_of h
    have conv {j} (t : (Nat.land (Nat.shiftRight (surv w e) (144*i.val)) 22300745198530623141535718272648361505980415).testBit j = true) :
        ∃ c ∈ sel l0 l1 l2 l3 i, 16*c.2+c.1 = j ∧ c.1 ≤ 8 ∧ c.2 ≤ 7 ∧ e.1.testBit c.1 = false ∧ c.2 ≠ e.2 := by
      change ((surv w e >>> (144*i.val)) &&& (2^144-1)).testBit j = true at t
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at t
      exact cellOf e a5 e7 i t.2 t.1
    obtain ⟨c1, m1, p1, a1, b1, u1, v1⟩ := conv hp
    obtain ⟨c2, m2, p2, a2, b2, u2, v2⟩ := conv hq
    obtain ⟨c3, m3, p3, a3, b3, u3, v3⟩ := conv hr
    have good (c : E) (m : c ∈ sel l0 l1 l2 l3 i) (c8 : c.1 ≤ 8) (c7 : c.2 ≤ 7) (u : e.1.testBit c.1 = false) (v : c.2 ≠ e.2) :
        mk c ∈ (boards l0 l1 l2 l3 i).filter (fun z => e.1.testBit z.1.val ≠ true ∧ z.2 ≠ col L e.1) := by
      refine Finset.mem_filter.mpr ⟨(zcell i _).mpr ⟨c, m, rfl⟩, ?_, ?_⟩
      · rw [x13 c8, u]; simp
      · rw [ce]; exact fun q => v (val (by omega) (by omega) q)
    refine Finset.two_lt_card.mpr ⟨_, good c1 m1 a1 b1 u1 v1, _, good c2 m2 a2 b2 u2 v2, _, good c3 m3 a3 b3 u3 v3, ?_, ?_, ?_⟩
    · intro q; have := mk_inj ⟨a1, b1⟩ ⟨a2, b2⟩ q; subst this; exact n1 (p1.symm.trans p2)
    · intro q; have := mk_inj ⟨a1, b1⟩ ⟨a3, b3⟩ q; subst this; exact n2 (p1.symm.trans p3)
    · intro q; have := mk_inj ⟨a2, b2⟩ ⟨a3, b3⟩ q; subst this; exact n3 (p2.symm.trans p3)

theorem sound6 (h : quick 6 false roots B L l0 l1 l2 l3 = true) : Pack6.OK roots B (col L) (boards l0 l1 l2 l3) := (core h).1
theorem soundShort (h : quick 5 true roots B L l0 l1 l2 l3 = true) : ShortPack.OK roots B (col L) (boards l0 l1 l2 l3) := by
  obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := core h
  exact ⟨a, b, c, d, e, f, g rfl⟩
end main
end EFL13M33Three.QuadNine.FastPal
