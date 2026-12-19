module
public import EFL13.M30Mixed.Plan
public import EFL13.Quick.PopCount
/-!
# `Plan.Valid` met getallen

Dezelfde voorwaarden als `Plan.Valid`, maar op maskers in plaats van verzamelingen.
-/
@[expose] public section
namespace EFLM30Mixed
open Finset EFL13Geometry EFLThreeFivesM25 EFLM34Overlap EFLMixedPairs EFLRestColours EFLMask EFLQuick

namespace Quick
noncomputable def mem (k : Nat) (l : List Nat) : Bool := anyL (fun a => Nat.beq a k) l
noncomputable def rep (gs : List (Nat × List Nat)) (k : Nat) : Nat :=
  List.rec k (fun g _ r => Bool.rec r g.1 (mem k g.2)) gs
noncomputable def ends (e : Edge) : Nat := two e.1.val e.2.val
noncomputable def meets (a b : Nat) : Bool := Bool.rec true false (Nat.beq (Nat.land a b) 0)
/-- som van de graden min een van de lijnen door `x` (gegeven als macht van twee) -/
noncomputable def load (K : List Nat) (x : Nat) : Nat :=
  List.rec 0 (fun k _ r => Bool.rec r (Nat.add (Nat.sub (pc k) 1) r) (meets k x)) K
noncomputable def bud (K : List Nat) (x : Nat) : Nat := Nat.div (Nat.sub 12 (load K x)) 2
noncomputable def steps (K : List Nat) (gs : List (Nat × List Nat)) (es : List Edge) : Bool :=
  List.rec true (fun e es r => Bool.rec false r (Nat.ble
    (Nat.add (Nat.add (Nat.add (bud K (Nat.pow 2 e.1.val)) (bud K (Nat.pow 2 e.2.val)))
      (cntL (fun g : Nat × List Nat => meets (ends e) g.1) gs)) (cntL (fun f => meets (ends e) (ends f)) es)) 12)) es
/-- verschillende lijnen met dezelfde vervanger raken elkaar niet; sluit ook dubbele lijnen uit -/
noncomputable def apart (gs : List (Nat × List Nat)) (K : List Nat) : Bool :=
  List.rec true (fun k l r => Bool.rec false r
    (allL (fun m => Bool.rec true (Nat.beq (Nat.land k m) 0) (Nat.beq (rep gs k) (rep gs m))) l)) K
noncomputable def shape (gs : List (Nat × List Nat)) (es : List Edge) (k : Nat) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Bool.rec (anyL (fun e => Nat.beq (ends e) (rep gs k)) es) true (anyL (fun g : Nat × List Nat => Nat.beq g.1 (rep gs k)) gs))
    (Bool.rec true false (Nat.beq (pc (rep gs k)) 3)))
    (Nat.beq (Nat.land k (rep gs k)) k)) (Nat.ble 1 k)) (Nat.ble k 8191)
noncomputable def small (g : Nat × List Nat) : Bool :=
  Bool.rec false (allL (fun a => Nat.ble a 8191) g.2) (Nat.ble g.1 8191)

theorem meets_iff {a b : Nat} : meets a b = true ↔ a &&& b ≠ 0 := by
  change (Bool.rec true false (Nat.beq (a &&& b) 0) : Bool) = true ↔ _
  cases h : a &&& b with
  | zero => simp [show Nat.beq 0 0 = true from rfl]
  | succ n => simp [show Nat.beq (n+1) 0 = false from rfl]

theorem mem_iff {k : Nat} {l : List Nat} : mem k l = true ↔ k ∈ l := by
  rw [mem, anyL_iff]
  constructor
  · rintro ⟨a, ha, e⟩; exact Nat.eq_of_beq_eq_true e ▸ ha
  · intro h; exact ⟨k, h, Nat.beq_refl k⟩

theorem mem_raw {k : Nat} {l : List Nat} (hk : k < 8192) (hl : ∀ a ∈ l, a < 8192) :
    decode 13 k ∈ rawFamily l ↔ k ∈ l := by
  simp only [rawFamily, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, e⟩; exact decode_inj (hl a ha) hk e ▸ ha
  · intro h; exact ⟨k, h, rfl⟩

theorem small_iff {g : Nat × List Nat} (h : small g = true) : g.1 < 8192 ∧ ∀ a ∈ g.2, a < 8192 := by
  obtain ⟨a, b⟩ := and_rec h
  rw [allL_iff] at b
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true a), fun x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (b x hx))⟩

theorem rep_eq (gs : List (Nat × List Nat)) (es : List Edge) (hg : ∀ g ∈ gs, small g = true) {k : Nat} (hk : k < 8192) :
    Plan.rep ⟨gs, es⟩ (decode 13 k) = decode 13 (rep gs k) ∧ rep gs k < 8192 := by
  induction gs with
  | nil => exact ⟨rfl, hk⟩
  | cons g gs ih =>
    have sm := small_iff (hg g (by simp))
    have m := mem_raw hk sm.2
    have r : rep (g :: gs) k = if mem k g.2 = true then g.1 else rep gs k := by
      change (Bool.rec (rep gs k) g.1 (mem k g.2) : Nat) = _
      cases mem k g.2 <;> rfl
    obtain ⟨i1, i2⟩ := ih fun x hx => hg x (by simp [hx])
    by_cases h : k ∈ g.2
    · rw [r, ite_eq_left (mem_iff.mpr h)]
      refine ⟨?_, sm.1⟩
      simp only [Plan.rep]
      rw [List.find?_cons_of_pos (by simpa using m.mpr h)]
    · rw [r, ite_eq_right (fun q => h (mem_iff.mp q))]
      refine ⟨?_, i2⟩
      rw [← i1]
      simp only [Plan.rep]
      rw [List.find?_cons_of_neg (by simpa using fun q => h (m.mp q))]

theorem line_eq (e : Edge) : line e = decode 13 (ends e) := (decode_two e.1 e.2).symm

theorem bit_iff (k x : Nat) : k.testBit x = true ↔ k &&& 2^x ≠ 0 := by
  constructor
  · intro h z
    have := congrArg (·.testBit x) z
    simp [Nat.testBit_and, h, Nat.testBit_two_pow_self] at this
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    exact hi.2 ▸ hi.1

theorem touch_iff {a b : Nat} (ha : a < 8192) : (decode 13 a ∩ decode 13 b).Nonempty ↔ meets a b = true := by
  rw [meets_iff, Finset.nonempty_iff_ne_empty, ← decode_land,
    Ne, decode_empty (n := 13) (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

theorem touches_le {Y : Type} (f : Y → Nat) (l : List Y) {m : Nat} (hm : m < 8192) :
    (touches ((l.map fun y => decode 13 (f y)).toFinset) (decode 13 m)).card ≤ cntL (fun y => meets m (f y)) l := by
  induction l with
  | nil => simp [touches]
  | cons y l ih =>
    rw [cntL_cons, touches, List.map_cons, List.toFinset_cons, filter_insert]
    split
    · rename_i h
      rw [ite_eq_left ((touch_iff hm).mp h)]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    · rename_i h
      rw [ite_eq_right (fun q => h ((touch_iff hm).mpr q))]
      exact ih

theorem bud_ge (K : List Nat) (small : ∀ k ∈ K, k < 8192) (nd : K.Nodup) (x : Fin 13) :
    budget (rawFamily K) x ≤ bud K (Nat.pow 2 x.val) := by
  have key : (∑ L ∈ incident (rawFamily K) x, (L.card - 1)) = load K (Nat.pow 2 x.val) := by
    induction K with
    | nil => rfl
    | cons k K ih =>
      have hk := small k (by simp)
      have nd' := List.nodup_cons.mp nd
      have bit : x ∈ decode 13 k ↔ meets k (2^x.val) = true := by
        rw [mem_decode, meets_iff]; exact bit_iff k x.val
      have r : load (k :: K) (Nat.pow 2 x.val) = if meets k (2^x.val) = true then (pc k - 1) + load K (Nat.pow 2 x.val) else load K (Nat.pow 2 x.val) := by
        change (Bool.rec (load K (Nat.pow 2 x.val)) ((pc k - 1) + load K (Nat.pow 2 x.val)) (meets k (2^x.val)) : Nat) = _
        cases meets k (2^x.val) <;> rfl
      have ih' := ih (fun a ha => small a (by simp [ha])) nd'.2
      rw [r, ← ih', incident, rawFamily, List.map_cons, List.toFinset_cons, filter_insert]
      by_cases h : x ∈ decode 13 k
      · rw [ite_eq_left h, ite_eq_left (bit.mp h), sum_insert, card_decode hk]; rfl
        intro q
        exact nd'.1 ((mem_raw hk fun a ha => small a (by simp [ha])).mp (mem_filter.mp q).1)
      · rw [ite_eq_right h, ite_eq_right (fun q => h (bit.mpr q))]; rfl
  rw [budget, key]; exact le_refl _

theorem peel_ok (K : List Nat) (small : ∀ k ∈ K, k < 8192) (nd : K.Nodup) (gs : List (Nat × List Nat)) (es : List Edge)
    (ok : steps K gs es = true) : peel (budget (rawFamily K)) (rawFamily (gs.map Prod.fst)) es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b⟩ := and_rec ok
    rw [peel, ih b, Bool.and_true]
    apply decide_eq_true
    have c : bud K (Nat.pow 2 e.1.val) + bud K (Nat.pow 2 e.2.val) + cntL (fun g : Nat × List Nat => meets (ends e) g.1) gs +
        cntL (fun f => meets (ends e) (ends f)) es ≤ 12 := Nat.le_of_ble_eq_true a
    have u := bud_ge K small nd e.1
    have v := bud_ge K small nd e.2
    have lt : ends e < 8192 := two_lt e.1 e.2
    have s := touches_le (fun g : Nat × List Nat => g.1) gs lt
    have t := touches_le (fun f : Edge => ends f) es lt
    rw [line_eq]
    have s' : (touches (rawFamily (gs.map Prod.fst)) (decode 13 (ends e))).card ≤ cntL (fun g : Nat × List Nat => meets (ends e) g.1) gs := by
      rw [rawFamily, List.map_map]; exact s
    have t' : (touches (family es) (decode 13 (ends e))).card ≤ cntL (fun f => meets (ends e) (ends f)) es := by
      rw [family, show line = fun f : Edge => decode 13 (ends f) from funext line_eq]; exact t
    omega

theorem apart_ok {gs : List (Nat × List Nat)} {K : List Nat} (h : apart gs K = true) :
    K.Pairwise (fun k m => rep gs k = rep gs m → k &&& m = 0) := by
  induction K with
  | nil => exact List.Pairwise.nil
  | cons k K ih =>
    obtain ⟨a, b⟩ := and_rec h
    rw [allL_iff] at a
    refine List.pairwise_cons.mpr ⟨fun m hm e => ?_, ih b⟩
    have := a m hm
    rw [e, Nat.beq_refl] at this
    exact Nat.eq_of_beq_eq_true this
end Quick

noncomputable def quick (K : List Nat) (gs : List (Nat × List Nat)) (es : List Edge) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Quick.steps K gs es) (Quick.apart gs K)) (allL (Quick.shape gs es) K)) (allL Quick.small gs)) (Nat.ble gs.length 3)

/-- Wie de toets op getallen doorstaat, heeft een geldig plan. -/
theorem Plan.of_quick {K : List Nat} {gs : List (Nat × List Nat)} {es : List Edge} (h : quick K gs es = true) :
    Plan.Valid (rawFamily K) ⟨gs, es⟩ := by
  obtain ⟨h1, h⟩ := and_rec h
  obtain ⟨h2, h⟩ := and_rec h
  obtain ⟨h3, h⟩ := and_rec h
  obtain ⟨h4, h5⟩ := and_rec h
  rw [allL_iff] at h2 h3
  have sh (k : Nat) (hk : k ∈ K) : k < 8192 ∧ k ≠ 0 ∧ k &&& Quick.rep gs k = k ∧ pc (Quick.rep gs k) ≠ 3 ∧
      ((∃ g ∈ gs, g.1 = Quick.rep gs k) ∨ ∃ e ∈ es, Quick.ends e = Quick.rep gs k) := by
    obtain ⟨a, s⟩ := and_rec (h3 k hk)
    obtain ⟨b, s⟩ := and_rec s
    obtain ⟨c, s⟩ := and_rec s
    obtain ⟨d, s⟩ := and_rec s
    refine ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true a), by have := Nat.le_of_ble_eq_true b; omega, Nat.eq_of_beq_eq_true c, ?_, ?_⟩
    · intro e
      have := not_rec d
      rw [e] at this; cases this
    · rcases or_rec s with s | s
      · obtain ⟨g, hg, e⟩ := (anyL_iff _ _).mp s
        exact Or.inl ⟨g, hg, Nat.eq_of_beq_eq_true e⟩
      · obtain ⟨g, hg, e⟩ := (anyL_iff _ _).mp s
        exact Or.inr ⟨g, hg, Nat.eq_of_beq_eq_true e⟩
  have pw := Quick.apart_ok h4
  have nd : K.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ pw
    rintro a b ha _ r rfl
    have := r rfl
    rw [Nat.and_self] at this
    exact (sh a ha).2.1 this
  have mem (L : Line) (hL : L ∈ rawFamily K) : ∃ k ∈ K, decode 13 k = L := List.mem_map.mp (List.mem_toFinset.mp hL)
  refine ⟨?_, ?_, ?_, Quick.peel_ok K (fun k hk => (sh k hk).1) nd gs es h5⟩
  · refine (List.toFinset_card_le _).trans ?_
    simpa using Nat.le_of_ble_eq_true h1
  · intro L hL
    obtain ⟨k, hk, rfl⟩ := mem L hL
    obtain ⟨a, _, c, d, e⟩ := sh k hk
    obtain ⟨r, lt⟩ := Quick.rep_eq gs es h2 a
    rw [r]
    refine ⟨?_, subset_decode c, by rw [card_decode lt]; exact d⟩
    rcases e with ⟨g, hg, e⟩ | ⟨g, hg, e⟩
    · refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g.1, List.mem_map.mpr ⟨g, hg, rfl⟩, by rw [e]⟩))
    · refine mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, by rw [Quick.line_eq, e]⟩))
  · intro L hL M hM ne e
    obtain ⟨k, hk, rfl⟩ := mem L hL
    obtain ⟨m, hm, rfl⟩ := mem M hM
    obtain ⟨r, lt⟩ := Quick.rep_eq gs es h2 (sh k hk).1
    obtain ⟨s, lt'⟩ := Quick.rep_eq gs es h2 (sh m hm).1
    rw [r, s] at e
    have e := decode_inj lt lt' e
    have km : k ≠ m := fun q => ne (by rw [q])
    refine (disjoint_decode (n := 13) (sh k hk).1).mpr ?_
    exact pw_mem (R := fun a b => Quick.rep gs a = Quick.rep gs b → a &&& b = 0)
      (fun a b f g => by rw [Nat.and_comm]; exact f g.symm) pw k hk m hm km e
end EFLM30Mixed
