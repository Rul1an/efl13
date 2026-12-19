module
public import EFL13.M33Three.ReciprocalQuickBase
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
/-!
# Snelle controle van een lang woord

`quick` controleert in één keer alles wat `Slim.proper_sound`, `Doubles.finish` en `Doubles.manyFast`
vragen. De cellen staan als bits in een getal; borden, paren en richtingen staan naast elkaar in stroken.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Quick
open Finset LL NineRows EFLLanes EFLQuick
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
open OddTwo.Small (col colour)
open OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

/-! ## Kleuren en cellen -/
def cval (w m : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight w (Nat.mul 4 m)) 15) 9
theorem col_val (w m : ℕ) : (col w m).val = cval w m := by
  change ((w >>> (4*m)) % 16) % 9 = ((w >>> (4*m)) &&& 15) % 9
  rw [show (15:ℕ) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem col_ne {w m : ℕ} {c : Shade} (h : cval w m ≠ c.val) : col w m ≠ c := by
  rintro rfl; exact h (col_val w m).symm

/-- per waarde `v` een strook van `L` bits: bit `i` staat aan als cel `i` waarde `v` heeft -/
noncomputable def tab (L : ℕ) (g : Cell → ℕ) (p : List Cell) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun z _ r j => Nat.lor (Nat.pow 2 (Nat.add (Nat.mul L (g z)) j)) (r (Nat.succ j))) p

theorem lane_inj {L a b i j : ℕ} (hi : i < L) (hj : j < L) (h : L*a+i = L*b+j) : a = b ∧ i = j := by
  have m := congrArg (· % L) h
  have d := congrArg (· / L) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at m
  have pos : 0 < L := by omega
  simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at d
  exact ⟨d, m⟩

theorem tab_bit {L : ℕ} (g : Cell → ℕ) {v i : ℕ} (hi : i < L) : ∀ (p : List Cell) (j : ℕ), j + p.length ≤ L →
    ((tab L g p j).testBit (L*v+i) = true ↔ j ≤ i ∧ ∃ z, p[i-j]? = some z ∧ g z = v)
  | [], j, _ => by simp [show tab L g [] j = 0 from rfl]
  | z :: p, j, h => by
    rw [List.length_cons] at h
    change (2^(L * g z + j) ||| tab L g p (j+1)).testBit _ = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, tab_bit g hi p (j+1) (by omega), Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (e | ⟨le, y, hy, gy⟩)
      · obtain ⟨a, b⟩ := lane_inj (by omega) hi e
        subst b; exact ⟨le_refl _, z, by simp, a⟩
      · refine ⟨by omega, y, ?_, gy⟩
        rw [show i - j = (i-(j+1)) + 1 by omega]; simpa using hy
    · rintro ⟨le, y, hy, gy⟩
      rcases Nat.eq_or_lt_of_le le with e | lt
      · subst e
        rw [Nat.sub_self] at hy
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy; left; rw [gy]
      · right
        refine ⟨lt, y, ?_, gy⟩
        rw [show i - j = (i-(j+1)) + 1 by omega] at hy; simpa using hy

theorem tab_bit0 {L v i : ℕ} (g : Cell → ℕ) {p : List Cell} (len : p.length = L) (hi : i < L) :
    (tab L g p 0).testBit (L*v+i) = true ↔ ∃ z, p[i]? = some z ∧ g z = v := by
  rw [tab_bit g hi p 0 (by omega)]; simp

/-- cellen op een punt van `m` -/
noncomputable def ptm (L PT m : ℕ) : ℕ := orBits (fun v => Nat.shiftRight PT (Nat.mul L v)) 13 m
/-- cellen met de kleur van `m` -/
def ctm (L CT w m : ℕ) : ℕ := Nat.shiftRight CT (Nat.mul L (cval w m))

/-- de gegevens van de tabellen -/
structure Tabs (p : List Cell) (L PT CT : ℕ) : Prop where
  len : p.length = L
  pt : PT = tab L (fun z => z.1.val) p 0
  ct : CT = tab L (fun z => z.2.val) p 0

variable {p : List Cell} {L PT CT w m i : ℕ} {z : Cell}

theorem Tabs.ptm_bit (T : Tabs p L PT CT) (hm : m < 8192) (hi : i < L) (hz : p[i]? = some z) :
    (ptm L PT m).testBit i = true ↔ m.testBit z.1.val = true := by
  rw [ptm, orBits_bit (show m < 2^13 from hm)]
  constructor
  · rintro ⟨v, hv, h⟩
    change (PT >>> (L*v)).testBit i = true at h
    rw [Nat.testBit_shiftRight, T.pt, tab_bit0 _ T.len hi] at h
    obtain ⟨y, hy, rfl⟩ := h
    rw [hz] at hy; obtain rfl := Option.some.inj hy; exact hv
  · intro h
    refine ⟨z.1.val, h, ?_⟩
    change (PT >>> (L*z.1.val)).testBit i = true
    rw [Nat.testBit_shiftRight, T.pt, tab_bit0 _ T.len hi]
    exact ⟨z, hz, rfl⟩
theorem Tabs.ctm_bit (T : Tabs p L PT CT) (hi : i < L) (hz : p[i]? = some z) :
    (ctm L CT w m).testBit i = true ↔ col w m = z.2 := by
  change (CT >>> (L*cval w m)).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight, T.ct, tab_bit0 _ T.len hi, ← col_val]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [hz] at hy; obtain rfl := Option.some.inj hy; exact (Fin.ext e).symm
  · rintro h; exact ⟨z, hz, by rw [h]⟩

/-! ## Cellen -/
noncomputable def distinct (p : List Cell) : ℕ → Bool :=
  List.rec (fun _ => true) (fun z _ r acc => force (Nat.pow 2 (Nat.add (Nat.mul 9 z.1.val) z.2.val)) fun b =>
    both (Nat.beq (Nat.land acc b) 0) (r (Nat.lor acc b))) p
theorem distinct_ok : ∀ (p : List Cell) (acc : ℕ), distinct p acc = true →
    p.Nodup ∧ ∀ z ∈ p, acc.testBit (9*z.1.val+z.2.val) = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | z :: p, acc, h => by
    change force (Nat.pow 2 (Nat.add (Nat.mul 9 z.1.val) z.2.val)) (fun b =>
      both (Nat.beq (Nat.land acc b) 0) (distinct p (Nat.lor acc b))) = true at h
    rw [force_eq, both_iff] at h
    obtain ⟨a, b⟩ := h
    have a : acc &&& 2^(9*z.1.val+z.2.val) = 0 := eq_beq a
    obtain ⟨nd, fr⟩ := distinct_ok p _ b
    have za : acc.testBit (9*z.1.val+z.2.val) = false := by
      have := congrArg (fun n : ℕ => n.testBit (9*z.1.val+z.2.val)) a
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
    have fr' : ∀ y ∈ p, acc.testBit (9*y.1.val+y.2.val) = false ∧ ¬ (9*z.1.val+z.2.val = 9*y.1.val+y.2.val) := by
      intro y hy
      have := fr y hy
      change (acc ||| 2^(9*z.1.val+z.2.val)).testBit _ = false at this
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, decide_eq_false_iff_not] at this
      exact this
    refine ⟨List.nodup_cons.mpr ⟨fun m => (fr' z m).2 rfl, nd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact za
    · exact (fr' y hy).1

noncomputable def cellsOK (p : List Cell) (L F PT CT u : ℕ) : Bool :=
  both (Nat.ble 4 L) (both (Nat.ble (Nat.succ PT) (Nat.pow 2 (Nat.mul 9 L)))
    (both (distinct p 0) (Nat.beq (Nat.land (Nat.shiftRight CT (Nat.mul L u)) F) 0)))

theorem firstNine_mem : ∀ x : Fin 13, x.val < 9 → x ∈ firstNine := by decide +kernel

theorem cells_sound {u : Shade} (T : Tabs p L PT CT) (h : cellsOK p L (2^L-1) PT CT u.val = true) :
    4 ≤ p.length ∧ p.Nodup ∧ (∀ z ∈ p, z.1 ∈ firstNine) ∧ p.all (fun z => z.2 != u) = true := by
  simp only [cellsOK, both_iff] at h
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨by rw [T.len]; exact Nat.le_of_ble_eq_true a, (distinct_ok p 0 c).1, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hz
    have hz' : p[i]? = some z := by rw [List.getElem?_eq_getElem hi, e]
    rw [T.len] at hi
    apply firstNine_mem
    by_contra no
    have big : PT.testBit (L*z.1.val+i) = true := by
      rw [T.pt, tab_bit0 _ T.len hi]; exact ⟨z, hz', rfl⟩
    have lt : PT < 2^(9*L) := Nat.le_of_ble_eq_true b
    have : 9*L ≤ L*z.1.val+i := by
      have := Nat.mul_le_mul_left L (show 9 ≤ z.1.val by omega)
      rw [Nat.mul_comm L 9] at this; omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) this))] at big
    cases big
  · refine List.all_eq_true.mpr fun z hz => ?_
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hz
    have hz' : p[i]? = some z := by rw [List.getElem?_eq_getElem hi, e]
    rw [T.len] at hi
    rw [bne_iff_ne]; rintro rfl
    have d := eq_beq d
    have on : ((CT >>> (L*z.2.val)) &&& (2^L-1)).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, T.ct, (tab_bit0 _ T.len hi).mpr ⟨z, hz', rfl⟩,
        Nat.testBit_two_pow_sub_one, decide_eq_true hi]; rfl
    have d : (CT >>> (L*z.2.val)) &&& (2^L-1) = 0 := d
    rw [d] at on; simp at on

/-! ## Lijnen -/
theorem twos_gen : ∀ m ∈ EFLOuter.gen [] 9 2 511, m ∈ twos := by decide +kernel
/-- alle tweepuntslijnen binnen `r` -/
noncomputable def inner (r : ℕ) : ℕ := orBits (fun v => force (Nat.pow 2 v) fun a => orBits (fun w => Nat.pow 2 (Nat.add a (Nat.pow 2 w))) 13 r) 13 r
/-- de toegestane tweepuntslijnen: bit `m` voor lijn `m` -/
noncomputable def edgeSet (R : Rep) : ℕ := Nat.xor twoSet (Nat.land twoSet (orAll inner R))

theorem pow_pair : ∀ v < 13, 2^v + 2^v ∉ twos := by decide +kernel
theorem pair_xor {v w : ℕ} (h : v ≠ w) (i : ℕ) : (2^v+2^w).testBit i = true ↔ i = v ∨ i = w := by
  have key {v w : ℕ} (lt : v < w) : (2^v+2^w).testBit i = true ↔ i = v ∨ i = w := by
    rw [Nat.add_comm, show 2^w + 2^v = 2^w * 1 + 2^v by rw [Nat.mul_one],
      Nat.testBit_two_pow_mul_add _ (Nat.pow_lt_pow_right (by decide) lt)]
    by_cases hi : i < w
    · simp only [hi, ite_true, Nat.testBit_two_pow, decide_eq_true_eq]; omega
    · simp only [hi, ite_false]
      by_cases e : i = w
      · subst e; simp
      · obtain ⟨d, hd⟩ : ∃ d, i - w = d+1 := ⟨i-w-1, by omega⟩
        rw [hd, Nat.testBit_succ]; simp; omega
  rcases Nat.lt_or_gt_of_ne h with a | a
  · exact key a
  · rw [Nat.add_comm, key a]; exact or_comm

theorem edge_bit {R : Rep} (small : ∀ r ∈ R, r < 8192) {m : ℕ} (hm : m ∈ Stripe3.edges R) :
    m ∈ R ∨ (edgeSet R).testBit m = true := by
  rcases List.mem_append.mp hm with h | h
  · exact .inl h
  obtain ⟨g, al⟩ := List.mem_filter.mp h
  right
  have two := twos_gen m g
  change (twoSet ^^^ (twoSet &&& orAll inner R)).testBit m = true
  rw [Nat.testBit_xor, Nat.testBit_and, (twoSet_bit m).mpr two]
  have : (orAll inner R).testBit m = false := by
    by_contra no
    obtain ⟨r, hr, b⟩ := (orAll_bit inner R m).mp (by simpa using no)
    have lt := small r hr
    obtain ⟨v, hv, b⟩ := (orBits_bit (show r < 2^13 from lt) m).mp b
    rw [force_eq] at b
    obtain ⟨w, hw, b⟩ := (orBits_bit (show r < 2^13 from lt) m).mp b
    have b : (2^(2^v+2^w)).testBit m = true := b
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at b
    subst b
    have v13 : v < 13 := by
      by_contra n
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show r < 2^13 from lt) (Nat.pow_le_pow_right (by decide) (by omega)))] at hv
      cases hv
    by_cases e : v = w
    · subst e; exact pow_pair v v13 two
    · have sub : (2^v+2^w) &&& r = 2^v+2^w := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        cases t : (2^v+2^w).testBit i with
        | false => rfl
        | true =>
          rcases (pair_xor e i).mp t with rfl | rfl
          · rw [hv]; rfl
          · rw [hw]; rfl
      have := List.all_eq_true.mp al r hr
      rw [sub] at this; simp at this
  rw [this]; rfl

theorem edgeSet_lt (R : Rep) : edgeSet R < 2^512 := by
  have a : twoSet < 2^512 := by decide +kernel
  exact Nat.xor_lt_two_pow a (Nat.lt_of_le_of_lt Nat.and_le_left a)

theorem edgeSet_two {R : Rep} {m : ℕ} (h : (edgeSet R).testBit m = true) : m ∈ twos := by
  have h : (twoSet ^^^ (twoSet &&& orAll inner R)).testBit m = true := h
  rw [← twoSet_bit]
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases t : twoSet.testBit m with
  | true => rfl
  | false => rw [t] at h; simp at h

/-- één lijn met de cellen die ze vrijlaat -/
noncomputable def lineOK (L F PT CT w m v : ℕ) : Bool :=
  both (Nat.ble (Nat.succ m) 8192) (force (ptm L PT m) fun a => force (ctm L CT w m) fun c =>
    both (Nat.beq (Nat.land (Nat.land a c) F) 0) (Nat.beq (Nat.land v (Nat.lor a c)) 0))

theorem line_sound {v : ℕ} (T : Tabs p L PT CT) (h : lineOK L (2^L-1) PT CT w m v = true) :
    m < 8192 ∧ (∀ z ∈ p, m.testBit z.1.val = false ∨ col w m ≠ z.2) ∧
      ∀ i z, p[i]? = some z → v.testBit i = true → Masks.canUse w m z = true := by
  simp only [lineOK, both_iff, force_eq] at h
  obtain ⟨a, b, c⟩ := h
  have a : m < 8192 := Nat.le_of_ble_eq_true a
  have b : (ptm L PT m &&& ctm L CT w m) &&& (2^L-1) = 0 := eq_beq b
  have c : v &&& (ptm L PT m ||| ctm L CT w m) = 0 := eq_beq c
  have idx {i : ℕ} {z : Cell} (hz : p[i]? = some z) : i < L := by
    rw [← T.len]; exact (List.getElem?_eq_some_iff.mp hz).1
  refine ⟨a, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hz
    have hz' : p[i]? = some z := by rw [List.getElem?_eq_getElem hi, e]
    by_contra no
    rw [not_or, not_not, Bool.not_eq_false] at no
    have t := congrArg (fun n : ℕ => n.testBit i) b
    simp only [Nat.testBit_and, (T.ptm_bit a (idx hz') hz').mpr no.1, (T.ctm_bit (idx hz') hz').mpr no.2,
      Nat.testBit_two_pow_sub_one, decide_eq_true (idx hz')] at t
    simp at t
  · intro i z hz hv
    have t := congrArg (fun n : ℕ => n.testBit i) c
    simp only [Nat.testBit_and, Nat.testBit_or, hv, Bool.true_and, Nat.zero_testBit, Bool.or_eq_false_iff] at t
    simp only [Masks.canUse, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    refine ⟨?_, fun e => ?_⟩
    · by_contra no
      rw [(T.ptm_bit a (idx hz) hz).mpr (by simpa using no)] at t; cases t.1
    · rw [(T.ctm_bit (idx hz) hz).mpr e] at t; cases t.2

/-- geen twee snijdende lijnen met dezelfde kleur -/
noncomputable def prop (w : ℕ) : List ℕ → ℕ → Bool :=
  List.rec (fun _ => true) (fun m _ r acc => force (Nat.mul m (Nat.pow 2 (Nat.mul 13 (cval w m)))) fun b =>
    both (Nat.beq (Nat.land acc b) 0) (r (Nat.lor acc b)))
theorem prop_ok (w : ℕ) : ∀ (l : List ℕ) (acc : ℕ), prop w l acc = true →
    (∀ m ∈ l, acc &&& (m * 2^(13*cval w m)) = 0) ∧ l.Pairwise (fun m n => m &&& n = 0 ∨ cval w m ≠ cval w n)
  | [], _, _ => ⟨by simp, List.Pairwise.nil⟩
  | m :: l, acc, h => by
    change force (Nat.mul m (Nat.pow 2 (Nat.mul 13 (cval w m)))) (fun b =>
      both (Nat.beq (Nat.land acc b) 0) (prop w l (Nat.lor acc b))) = true at h
    rw [force_eq, both_iff] at h
    obtain ⟨a, b⟩ := h
    have a : acc &&& (m * 2^(13*cval w m)) = 0 := eq_beq a
    obtain ⟨fr, pw⟩ := prop_ok w l _ b
    have fr : ∀ n ∈ l, acc &&& (n * 2^(13*cval w n)) = 0 ∧ (m * 2^(13*cval w m)) &&& (n * 2^(13*cval w n)) = 0 := by
      intro n hn
      have := fr n hn
      change (acc ||| (m * 2^(13*cval w m))) &&& _ = 0 at this
      rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at this; exact this
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun n hn => ?_, pw⟩⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact a
      · exact (fr n hn).1
    · by_cases e : cval w m = cval w n
      · left
        have := (fr n hn).2
        rw [← e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq] at this
        exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.two_pow_pos _).ne'
      · exact .inr e

noncomputable def linesOK (R : Rep) (w : ℕ) (V : Doubles.Fields) (E : List ℕ) (m0 n0 u L F PT CT : ℕ) : Bool :=
  both (all (fun m => lineOK L F PT CT w m 0) R)
    (both (all (fun a => both (Nat.ble a.2 F) (lineOK L F PT CT w a.1 a.2)) V)
      (both (mapF Prod.fst V fun VL => prop w (List.rec VL (fun a _ r => a :: r) R) 0)
        (force (edgeSet R) fun ES => both (Nat.beq (Nat.land ES (orAll (fun a => Nat.pow 2 a.1) V)) ES)
          (both (force (Nat.xor ES (Nat.land ES (setOf E))) fun X => all (fun m => Bool.rec (Nat.beq (cval w m) u) true (Nat.beq (Nat.land (Nat.shiftRight X m) 1) 0)) twos)
            (both (Bool.rec true false (Nat.beq m0 n0))
              (all (fun m => both (Nat.beq (Nat.land (Nat.shiftRight ES m) 1) 1) (Bool.rec true false (Nat.beq (cval w m) u))) [m0,n0]))))))

theorem lines_sound {R : Rep} {u : Shade} {V : Doubles.Fields} {E : List ℕ} {m0 n0 : ℕ} (T : Tabs p L PT CT)
    (nine : ∀ z ∈ p, z.1 ∈ firstNine)
    (h : linesOK R w V E m0 n0 u.val L (2^L-1) PT CT = true) :
    Slim.proper R w = true ∧ SlimCells.domain R w u E = true ∧ (Doubles.screen V = true → Doubles.basic R w p V = true) ∧
      m0 ≠ n0 ∧ Doubles.present R w u m0 = true ∧ Doubles.present R w u n0 = true ∧ ∀ a ∈ V, a.1 < 8192 ∧ a.2 < 2^L := by
  simp only [linesOK, both_iff, mapF_eq, force_eq] at h
  obtain ⟨hR, hV, hp, hc, hd, hn, hm⟩ := h
  rw [all_iff] at hR hV hm
  have fR r (hr : r ∈ R) := line_sound T (hR r hr)
  have fV a (ha : a ∈ V) := line_sound T (both_iff.mp (hV a ha)).2
  have vb a (ha : a ∈ V) : a.2 < 2^L := by
    have := Nat.le_of_ble_eq_true (both_iff.mp (hV a ha)).1
    have := Nat.two_pow_pos L; omega
  have app : (List.rec (V.map Prod.fst) (fun a _ r => a :: r) R : List ℕ) = R ++ V.map Prod.fst := by
    clear hR fR hc hd hm hp
    induction R with
    | nil => rfl
    | cons a R ih => exact congrArg (a :: ·) ih
  rw [app] at hp
  obtain ⟨_, pw⟩ := prop_ok w _ _ hp
  have hc : edgeSet R &&& orAll (fun a => 2^a.1) V = edgeSet R := eq_beq hc
  have cov (m) (h : m ∈ Stripe3.edges R) : m ∈ R ∨ ((edgeSet R).testBit m = true ∧ m ∈ V.map Prod.fst) := by
    rcases edge_bit (fun r hr => (fR r hr).1) h with h | h
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      have h' := h
      rw [← hc, Nat.testBit_and, Bool.and_eq_true] at h'
      obtain ⟨a, ha, b⟩ := (orAll_bit _ V m).mp h'.2
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at b
      exact List.mem_map.mpr ⟨a, ha, b⟩
  have inX (m) (h : m ∈ Stripe3.edges R) : m ∈ R ++ V.map Prod.fst :=
    List.mem_append.mpr ((cov m h).imp id And.right)
  have pre (m) (b : both (Nat.beq (Nat.land (Nat.shiftRight (edgeSet R) m) 1) 1) (Bool.rec true false (Nat.beq (cval w m) u.val)) = true) :
      Doubles.present R w u m = true := by
    obtain ⟨b, c⟩ := both_iff.mp b
    have b : (edgeSet R >>> m) &&& 1 = 1 := eq_beq b
    have on : (edgeSet R).testBit m = true := by
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at b
      rw [Nat.testBit_eq_decide_div_mod_eq, b]; rfl
    have ne : cval w m ≠ u.val := by
      intro e; rw [e, show Nat.beq u.val u.val = true from Nat.beq_refl _] at c; cases c
    have fin : ∀ m ∈ twos, m < 8192 ∧ EFLMask.decode 13 m ⊆ firstNine ∧ (EFLMask.decode 13 m).card = 2 := by decide +kernel
    have tw := edgeSet_two on
    simp only [Doubles.present, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true]
    refine ⟨⟨fin m tw, col_ne ne⟩, fun j hj sub => ?_⟩
    have inr : (inner j).testBit m = true := by
      have small := (fR j hj).1
      obtain ⟨v, hv, w', hw', ne', e⟩ : ∃ v < 13, ∃ w < 13, v ≠ w ∧ 2^v+2^w = m :=
        (show ∀ m ∈ twos, ∃ v < 13, ∃ w < 13, v ≠ w ∧ 2^v+2^w = m by decide +kernel) m tw
      have bitj (i : ℕ) (hi : i < 13) (b : m.testBit i = true) : j.testBit i = true := by
        have := sub (show (⟨i, hi⟩ : Fin 13) ∈ EFLMask.decode 13 m by simpa [EFLMask.decode] using b)
        simpa [EFLMask.decode] using this
      refine (orBits_bit (show j < 2^13 from small) m).mpr ⟨v, bitj v hv (by rw [← e, pair_xor ne']; exact .inl rfl), ?_⟩
      rw [force_eq]
      refine (orBits_bit (show j < 2^13 from small) m).mpr ⟨w', bitj w' hw' (by rw [← e, pair_xor ne']; exact .inr rfl), ?_⟩
      change (2^(2^v+2^w')).testBit m = true
      rw [e, Nat.testBit_two_pow_self]
    have on' : (twoSet ^^^ (twoSet &&& orAll inner R)).testBit m = true := on
    rw [Nat.testBit_xor, Nat.testBit_and, (orAll_bit inner R m).mpr ⟨j, hj, inr⟩] at on'
    simp at on'
  have hm0 := pre m0 (hm m0 (by simp))
  have hn0 := pre n0 (hm n0 (by simp))
  refine ⟨?_, ?_, ?_, ?_, hm0, hn0, fun a ha => ⟨(fV a ha).1, vb a ha⟩⟩
  · refine List.all_eq_true.mpr fun m hm => List.all_eq_true.mpr fun n hn => ?_
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    by_cases e : m = n
    · exact .inl (.inl e)
    · have := pairwise_all (fun _ _ h => h.imp (fun h => by rwa [Nat.and_comm]) Ne.symm) pw m (inX m hm) n (inX n hn) e
      rcases this with h | h
      · exact .inl (.inr h)
      · right; intro c; apply h; rw [← col_val, ← col_val, c]
  · refine List.all_eq_true.mpr fun m hm => ?_
    simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
    rcases cov m hm with h | ⟨h, _⟩
    · exact .inl (.inl h)
    · by_cases he : m ∈ E
      · exact .inr he
      · left; right
        have := (all_iff.mp hd) m (edgeSet_two h)
        have on : (edgeSet R ^^^ (edgeSet R &&& setOf E)).testBit m = true := by
          rw [Nat.testBit_xor, Nat.testBit_and, h]
          have : (setOf E).testBit m = false := by rw [← Bool.not_eq_true, setOf_bit]; exact he
          rw [this]; rfl
        have z : Nat.beq (Nat.land (Nat.shiftRight (Nat.xor (edgeSet R) (Nat.land (edgeSet R) (setOf E))) m) 1) 0 = false := by
          rw [low_zero]
          change (!((edgeSet R ^^^ (edgeSet R &&& setOf E)) >>> m).testBit 0) = false
          rw [Nat.testBit_shiftRight, Nat.add_zero, on]; rfl
        rw [z] at this
        exact Fin.ext (by rw [col_val]; exact eq_beq this)
  · intro scr
    simp only [Doubles.basic, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_, scr⟩
    · refine List.all_eq_true.mpr fun m hm => ?_
      simp only [Bool.or_eq_true, List.contains_iff_mem]
      exact (cov m hm).imp id And.right
    · refine List.all_eq_true.mpr fun z hz => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
      refine ⟨nine z hz, fun m hm => ?_⟩
      rcases List.mem_append.mp hm with h | h
      · exact (fR m h).2.1 z hz
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        exact (fV a ha).2.1 z hz
    · refine List.all_eq_true.mpr fun a ha => ?_
      simp only [Doubles.marks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨by rw [T.len]; exact vb a ha, ?_⟩
      rintro ⟨z, i⟩ hz
      by_cases hb : a.2.testBit i = true
      · right; exact (fV a ha).2.2 i z (List.mem_zipIdx_iff_getElem?.mp hz) hb
      · left; simpa using hb
  · intro e
    rw [e, show Nat.beq n0 n0 = true from Nat.beq_refl _] at hn; cases hn

/-! ## Twee lijnen laten samen vier cellen over -/
noncomputable def screenOK (h : ℕ) (V : Doubles.Fields) : Bool :=
  force (pk (Nat.succ h) (fun _ => 1) V) fun o => force (Nat.shiftLeft o h) fun H =>
  force (pk (Nat.succ h) Prod.fst V) fun VF => force (pk (Nat.succ h) Prod.snd V) fun VP =>
  all (fun a => force (Nat.land VP (Nat.mul o a.2)) fun x => force (clr o H x) fun y => force (clr o H y) fun z =>
    force (clr o H z) fun t => Nat.beq (live o H (Nat.lor t (Nat.land VF (Nat.mul o a.1)))) H) V

theorem screen_sound {h : ℕ} {V : Doubles.Fields} (hV : ∀ a ∈ V, a.1 < 2^h ∧ a.2 < 2^h) (ok : screenOK h V = true) :
    Doubles.screen V = true := by
  simp only [screenOK, force_eq, all_iff] at ok
  have ho : Is (h+1) V _ (fun _ => 1) := is_ones (by omega)
  have hH := is_top ho
  have h1 : Is (h+1) V _ Prod.fst := Is.of _ fun a ha => lt_top (hV a ha).1
  have h2 : Is (h+1) V _ Prod.snd := Is.of _ fun a ha => lt_top (hV a ha).2
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
  have x := h2.land (ho.const a.2 (lt_top (hV a ha).2))
  have bx : ∀ i ∈ V, i.2 &&& a.2 < 2^h := fun i _ => land_lt (hV a ha).2
  have y := is_clr ho hH x bx
  have z := is_clr ho hH y (clr_lt bx)
  have t := is_clr ho hH z (clr_lt (clr_lt bx))
  have m := h1.land (ho.const a.1 (lt_top (hV a ha).1))
  have e := is_live_all ho hH (t.lor m) (fun i hi => Nat.or_lt_two_pow (clr_lt (clr_lt (clr_lt bx)) i hi) (land_lt (hV a ha).1))
    (eq_beq (ok a ha)) b hb
  simp only [Bool.or_eq_true, bne_iff_ne]
  by_cases g : a.1 &&& b.1 = 0
  · right
    rw [Nat.and_comm b.1, g, Nat.or_zero] at e
    simp only [Doubles.four, bne_iff_ne]
    rw [Nat.and_comm a.2]; exact e
  · exact .inl g

/-! ## Borden -/
variable {D : Masks.Data}
def row (D : Masks.Data) (F i : ℕ) : ℕ := Nat.land (Nat.shiftRight D.pack (Nat.mul D.width i)) F
theorem row_bit {i j : ℕ} : (row D (2^L-1) i).testBit j = true ↔ j < L ∧ D.pack.testBit (D.width*i+j) = true := by
  change ((D.pack >>> (D.width*i)) &&& (2^L-1)).testBit j = true ↔ _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, and_comm]
theorem row_lt (i : ℕ) : row D (2^L-1) i < 2^L := land_lt (full_lt L)

theorem slot_mem {i : ℕ} {z : Cell} : z ∈ D.slot i ↔ ∃ j, D.pool[j]? = some z ∧ D.pack.testBit (D.width*i+j) = true := by
  simp only [Masks.Data.slot, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨y, j⟩, ⟨a, b⟩, rfl⟩; exact ⟨j, a, b⟩
  · rintro ⟨j, a, b⟩; exact ⟨(z, j), ⟨a, b⟩, rfl⟩
theorem slot_nodup (nd : D.pool.Nodup) (i : ℕ) : (D.slot i).Nodup := by
  have : (D.slot i).Sublist (D.pool.zipIdx.map Prod.fst) := List.filter_sublist.map _
  rw [List.zipIdx_map_fst] at this
  exact nd.sublist this
theorem slot_count {i : ℕ} (q : Cell → Bool) (l : List ℕ) (nd : l.Nodup)
    (h : ∀ j ∈ l, ∃ z, D.pool[j]? = some z ∧ D.pack.testBit (D.width*i+j) = true ∧ q z = true) :
    l.length ≤ ((D.slot i).filter q).length := by
  let S := (D.pool.zipIdx.filter fun z => D.pack.testBit (D.width*i + z.2)).filter (q ∘ Prod.fst)
  have e : (D.slot i).filter q = S.map Prod.fst := by rw [Masks.Data.slot, List.filter_map]
  rw [e, List.length_map, ← List.length_map (f := Prod.snd)]
  refine (nd.subperm fun j hj => ?_).length_le
  obtain ⟨z, a, b, c⟩ := h j hj
  exact List.mem_map.mpr ⟨(z,j), List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr a, b⟩, c⟩, rfl⟩
theorem pool_inj (nd : D.pool.Nodup) {i j : ℕ} {z : Cell} (a : D.pool[i]? = some z) (b : D.pool[j]? = some z) : i = j := by
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp b
  exact (nd.getElem_inj_iff).mp (ei.trans ej.symm)

theorem flip_lt {k i : ℕ} (h : i < 2*k) : i ^^^ 1 < 2*k := by
  have e : (i ^^^ 1) / 2 = i / 2 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]; simp
  omega
theorem flip_flip (i : ℕ) : (i ^^^ 1) ^^^ 1 = i := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def nine : List ℕ := [0,1,2,3,4,5,6,7,8]
noncomputable def spreadOK (L F o H P tb : ℕ) : Bool :=
  all (fun v => Nat.beq (clr o H (Nat.land P (Nat.mul o (Nat.land (Nat.shiftRight tb (Nat.mul L v)) F)))) 0) nine

noncomputable def boardOK (D : Masks.Data) (L F PT CT n o H P : ℕ) : Bool :=
  both (force (clr o H P) fun a => force (clr o H a) fun b => force (clr o H b) fun c => force (clr o H c) fun d => Nat.beq (live o H d) H)
    (both (spreadOK L F o H P PT) (both (spreadOK L F o H P CT)
      (all (fun i => Nat.beq (Nat.land (row D F i) (row D F (Nat.xor i 1))) 0) (List.range n))))

structure Lanes (D : Masks.Data) (L n o H P : ℕ) : Prop where
  ho : Is (L+1) (List.range n) o (fun _ => 1)
  hH : Is (L+1) (List.range n) H (fun _ => 2^L)
  hP : Is (L+1) (List.range n) P (row D (2^L-1))

variable {n o H P : ℕ}
theorem spread_sound (K : Lanes D L n o H P) (g : Cell → ℕ) (len : D.pool.length = L)
    (ok : spreadOK L (2^L-1) o H P (tab L g D.pool 0) = true) {i : ℕ} (hi : i < n)
    (small : ∀ z ∈ D.pool, g z < 9) : ∀ x ∈ D.slot i, ∀ y ∈ D.slot i, g x = g y → x = y := by
  intro x hx y hy e
  obtain ⟨a, ha, pa⟩ := slot_mem.mp hx
  obtain ⟨b, hb, pb⟩ := slot_mem.mp hy
  have la : a < L := by rw [← len]; exact (List.getElem?_eq_some_iff.mp ha).1
  have lb : b < L := by rw [← len]; exact (List.getElem?_eq_some_iff.mp hb).1
  have hv : g x ∈ nine := by
    have := small x (List.mem_of_getElem? ha)
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false]; omega
  have q := eq_beq (all_iff.mp ok _ hv)
  have m : ((tab L g D.pool 0) >>> (L * g x)) &&& (2^L-1) < 2^L := land_lt (full_lt L)
  have s := is_clr K.ho K.hH (K.hP.land (K.ho.const _ (lt_top m))) (fun _ _ => land_lt m)
  have z := s.eq (zero_is _) q i (List.mem_range.mpr hi)
  have on {j : ℕ} {t : Cell} (hj : D.pool[j]? = some t) (lj : j < L) (pj : D.pack.testBit (D.width*i+j) = true) (et : g t = g x) :
      (row D (2^L-1) i &&& (((tab L g D.pool 0) >>> (L * g x)) &&& (2^L-1))).testBit j = true := by
    rw [Nat.testBit_and, row_bit.mpr ⟨lj, pj⟩, Nat.testBit_and, Nat.testBit_shiftRight, (tab_bit0 g len lj).mpr ⟨t, hj, et⟩,
      Nat.testBit_two_pow_sub_one, decide_eq_true lj]; rfl
  have := clear_one z (on ha la pa rfl) (on hb lb pb e.symm)
  subst this
  rw [ha] at hb; exact Option.some.inj hb

theorem board_sound {PT CT : ℕ} (T : Tabs D.pool L PT CT) (K : Lanes D L (2*D.pairs) o H P) (nd : D.pool.Nodup)
    (hn : ∀ z ∈ D.pool, z.1.val < 9) (ok : boardOK D L (2^L-1) PT CT (2*D.pairs) o H P = true) : Masks.boards D = true := by
  simp only [boardOK, both_iff, force_eq] at ok
  obtain ⟨a, b, c, d⟩ := ok
  rw [T.pt] at b; rw [T.ct] at c
  have bP : ∀ i ∈ List.range (2*D.pairs), row D (2^L-1) i < 2^L := fun i _ => row_lt i
  have c1 := is_clr K.ho K.hH K.hP bP
  have c2 := is_clr K.ho K.hH c1 (clr_lt bP)
  have c3 := is_clr K.ho K.hH c2 (clr_lt (clr_lt bP))
  have c4 := is_clr K.ho K.hH c3 (clr_lt (clr_lt (clr_lt bP)))
  have big := is_live_all K.ho K.hH c4 (clr_lt (clr_lt (clr_lt (clr_lt bP)))) (eq_beq a)
  have five (i : ℕ) (hi : i < 2*D.pairs) : Masks.five D.pool (D.slot i) = true := by
    obtain ⟨l, len, lnd, hl⟩ := clears_many (n := 4) (x := row D (2^L-1) i) (big i (List.mem_range.mpr hi))
    simp only [Masks.five, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := slot_count (i := i) (fun _ => true) l lnd (fun j hj => by
        obtain ⟨p, q⟩ := row_bit.mp (hl j hj)
        rw [← T.len] at p
        exact ⟨D.pool[j], List.getElem?_eq_getElem p, q, rfl⟩)
      simpa [len] using this
    · exact List.Nodup.map_on (fun x hx y hy e => spread_sound K (fun z => z.1.val) T.len b hi hn x hx y hy (congrArg Fin.val e)) (slot_nodup nd i)
    · exact List.Nodup.map_on (fun x hx y hy e => spread_sound K (fun z => z.2.val) T.len c hi (fun z _ => z.2.isLt) x hx y hy (congrArg Fin.val e)) (slot_nodup nd i)
    · intro z hz; obtain ⟨j, hj, _⟩ := slot_mem.mp hz; exact List.mem_of_getElem? hj
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi : i < 2*D.pairs := List.mem_range.mp hi
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨five i hi, five _ (flip_lt hi)⟩, fun x hx => ?_⟩
  by_contra no
  obtain ⟨j, hj, pj⟩ := slot_mem.mp hx
  obtain ⟨k, hk, pk⟩ := slot_mem.mp (show x ∈ D.slot (i ^^^ 1) by simpa using no)
  obtain rfl := pool_inj nd hj hk
  have z : row D (2^L-1) i &&& row D (2^L-1) (i ^^^ 1) = 0 := eq_beq (all_iff.mp d i (List.mem_range.mpr hi))
  have lj : j < L := by rw [← T.len]; exact (List.getElem?_eq_some_iff.mp hj).1
  have t := congrArg (fun n : ℕ => n.testBit j) z
  simp only [Nat.testBit_and, row_bit.mpr ⟨lj, pj⟩, row_bit.mpr ⟨lj, pk⟩, Nat.zero_testBit] at t
  simp at t

/-! ## Levende richtingen -/
noncomputable def hurt (D : Masks.Data) (F n l : ℕ) : ℕ := orBits (fun i => Nat.lor (row D F i) (row D F (Nat.xor i 1))) n l
noncomputable def poolOK (D : Masks.Data) (F n : ℕ) : Bool :=
  both (all (fun l => Nat.ble (Nat.succ l) (Nat.pow 2 n)) D.live)
    (Nat.beq (orAll (fun l => Nat.xor F (Nat.land F (hurt D F n l))) D.live) F)
theorem pool_sound (len : D.pool.length = L) (nd : D.pool.Nodup) (ok : poolOK D (2^L-1) (2*D.pairs) = true) :
    (D.pool.all fun z => D.live.any (Masks.avoids D z)) = true := by
  obtain ⟨a, b⟩ := both_iff.mp ok
  have a l (hl : l ∈ D.live) : l < 2^(2*D.pairs) := Nat.le_of_ble_eq_true (all_iff.mp a l hl)
  have b := eq_beq b
  refine List.all_eq_true.mpr fun z hz => ?_
  obtain ⟨j, lj, e⟩ := List.getElem_of_mem hz
  have hj : D.pool[j]? = some z := by rw [List.getElem?_eq_getElem lj, e]
  rw [len] at lj
  have on : (orAll (fun l => Nat.xor (2^L-1) (Nat.land (2^L-1) (hurt D (2^L-1) (2*D.pairs) l))) D.live).testBit j = true := by
    rw [b, Nat.testBit_two_pow_sub_one]; exact decide_eq_true lj
  obtain ⟨l, hl, t⟩ := (orAll_bit _ _ j).mp on
  refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
  have t : ((2^L-1) ^^^ ((2^L-1) &&& hurt D (2^L-1) (2*D.pairs) l)).testBit j = true := t
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true lj] at t
  have t : (hurt D (2^L-1) (2*D.pairs) l).testBit j = false := by simpa using t
  have key (i : ℕ) (hi : l.testBit i = true) : D.pack.testBit (D.width*i+j) = false ∧ D.pack.testBit (D.width*(i^^^1)+j) = false := by
    by_contra no
    have : (hurt D (2^L-1) (2*D.pairs) l).testBit j = true := by
      refine (orBits_bit (a l hl) j).mpr ⟨i, hi, ?_⟩
      change (row D (2^L-1) i ||| row D (2^L-1) (i^^^1)).testBit j = true
      rw [Nat.testBit_or, Bool.or_eq_true, row_bit, row_bit]
      by_contra n2; apply no
      simp only [lj, true_and, not_or, Bool.not_eq_true] at n2; exact n2
    rw [t] at this; cases this
  have out (i : ℕ) (f : D.pack.testBit (D.width*i+j) = false) : (D.slot i).contains z = false := by
    by_contra no
    obtain ⟨k, hk, pk⟩ := slot_mem.mp (show z ∈ D.slot i by simpa using no)
    obtain rfl := pool_inj nd hj hk
    rw [f] at pk; cases pk
  simp only [Masks.avoids, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨a l hl, fun i _ => ?_⟩
  by_cases hb : l.testBit i = true
  · right; exact ⟨out i (key i hb).1, out _ (key i hb).2⟩
  · left; simpa using hb

/-! ## Enkele lijnen -/
def bit1 (a i : ℕ) : ℕ := Nat.land (Nat.shiftRight a i) 1
theorem bit1_eq (a i : ℕ) : bit1 a i = if a.testBit i then 1 else 0 := by
  change (a >>> i) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^i) with h | h <;> simp [h]
noncomputable def need (L n : ℕ) (a : ℕ × ℕ) : ℕ :=
  pk (Nat.succ L) (fun i => Nat.mul (Nat.pow 2 L) (Nat.lor (bit1 a.1 i) (bit1 a.2 (Nat.xor i 1)))) (List.range n)
theorem need_is (L n : ℕ) (a : ℕ × ℕ) :
    Is (L+1) (List.range n) (need L n a) (fun i => if a.1.testBit i || a.2.testBit (i ^^^ 1) then 2^L else 0) := by
  refine ⟨pk_congr fun i _ => ?_, fun i _ => ?_⟩
  · change 2^L * (bit1 a.1 i ||| bit1 a.2 (i^^^1)) = _
    rw [bit1_eq, bit1_eq]
    cases a.1.testBit i <;> cases a.2.testBit (i^^^1) <;> simp
  · beta_reduce
    split
    · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L)
    · exact Nat.two_pow_pos _

noncomputable def sidesOK (D : Masks.Data) (w : ℕ) (E : List ℕ) (L F PT CT n o H P : ℕ) : Bool :=
  mapF (need L n) D.directions fun Rs => all (fun m => both (Nat.ble (Nat.succ m) 8192)
    (force (Nat.xor F (Nat.land F (Nat.lor (ptm L PT m) (ctm L CT w m)))) fun U => force (Nat.land P (Nat.mul o U)) fun x =>
      force (clr o H x) fun y => force (clr o H y) fun z => force (live o H z) fun N => any (fun r => Nat.beq (Nat.land N r) r) Rs)) E

theorem sides_sound {E : List ℕ} (T : Tabs D.pool L PT CT) (K : Lanes D L (2*D.pairs) o H P)
    (ok : sidesOK D w E L (2^L-1) PT CT (2*D.pairs) o H P = true) : (E.all fun m => D.directions.any (Masks.sides D w m)) = true := by
  simp only [sidesOK, mapF_eq, all_iff] at ok
  refine List.all_eq_true.mpr fun m hm => ?_
  obtain ⟨a, b⟩ := both_iff.mp (ok m hm)
  have a : m < 8192 := Nat.le_of_ble_eq_true a
  simp only [force_eq] at b
  obtain ⟨r, hr, b⟩ := any_iff.mp b
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
  let U := (2^L-1) ^^^ ((2^L-1) &&& (ptm L PT m ||| ctm L CT w m))
  have uL : U < 2^L := Nat.xor_lt_two_pow (full_lt L) (Nat.lt_of_le_of_lt Nat.and_le_left (full_lt L))
  have x := K.hP.land (K.ho.const U (lt_top uL))
  have bx : ∀ i ∈ List.range (2*D.pairs), row D (2^L-1) i &&& U < 2^L := fun _ _ => land_lt uL
  have y := is_clr K.ho K.hH x bx
  have z := is_clr K.ho K.hH y (clr_lt bx)
  have big := is_live K.ho K.hH z (clr_lt (clr_lt bx)) (need_is L (2*D.pairs) d) (eq_beq b)
  have three (i : ℕ) (hi : i < 2*D.pairs) (g : (d.1.testBit i || d.2.testBit (i^^^1)) = true) :
      3 ≤ ((D.slot i).filter (Masks.canUse w m)).length := by
    obtain ⟨l, len, nd, hl⟩ := clears_many (n := 2) (x := row D (2^L-1) i &&& U) (big i (List.mem_range.mpr hi) g)
    refine Nat.le_trans (Nat.le_of_eq len.symm) (slot_count _ l nd fun j hj => ?_)
    have t := hl j hj
    rw [Nat.testBit_and, Bool.and_eq_true] at t
    obtain ⟨lj, pj⟩ := row_bit.mp t.1
    have hz := List.getElem?_eq_getElem (show j < D.pool.length by rw [T.len]; exact lj)
    refine ⟨_, hz, pj, ?_⟩
    have u := t.2
    simp only [U, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true lj, Bool.true_and] at u
    have u : (ptm L PT m).testBit j = false ∧ (ctm L CT w m).testBit j = false := by
      rw [← Bool.or_eq_false_iff]; simpa using u
    simp only [Masks.canUse, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    refine ⟨?_, fun e => ?_⟩
    · by_contra no
      rw [(T.ptm_bit a lj hz).mpr (by simpa using no)] at u; cases u.1
    · rw [(T.ctm_bit lj hz).mpr e] at u; cases u.2
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi : i < 2*D.pairs := List.mem_range.mp hi
  simp only [Masks.testSide, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · by_cases g : d.1.testBit i = true
    · right; exact three i hi (by rw [g]; rfl)
    · left; simpa using g
  · by_cases g : d.2.testBit i = true
    · right; exact three _ (flip_lt hi) (by rw [flip_flip, g, Bool.or_true])
    · left; simpa using g

/-! ## Elke twee richtingen delen elk levend paar -/
noncomputable def meetOK (D : Masks.Data) (n : ℕ) : Bool :=
  force (Nat.sub (Nat.pow 2 n) 1) fun F =>
  force (pk (Nat.succ n) (fun _ => 1) (D.directions ×ˢ D.live)) fun o => force (Nat.shiftLeft o n) fun H =>
  force (pk (Nat.succ n) (fun x => Nat.land (Nat.land x.1.2 x.2) F) (D.directions ×ˢ D.live)) fun T =>
  all (fun a => Nat.beq (live o H (Nat.land T (Nat.mul o (Nat.land a.1 F)))) H) D.directions
theorem meet_sound {n : ℕ} (ok : meetOK D n = true) : Masks.intersects D = true := by
  simp only [meetOK, force_eq, all_iff] at ok
  have ho : Is (n+1) (D.directions ×ˢ D.live) _ (fun _ => 1) := is_ones (by omega)
  have hT : Is (n+1) (D.directions ×ˢ D.live) _ (fun x => Nat.land (Nat.land x.1.2 x.2) (2^n-1)) :=
    Is.of _ fun _ _ => lt_top (land_lt (full_lt n))
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => List.all_eq_true.mpr fun l hl => ?_
  have m : a.1 &&& (2^n-1) < 2^n := land_lt (full_lt n)
  have := is_live_all ho (is_top ho) (hT.land (ho.const _ (lt_top m))) (fun _ _ => land_lt m) (eq_beq (ok a ha)) (b,l)
    (List.mem_product.mpr ⟨hb, hl⟩)
  rw [bne_iff_ne]; intro z; apply this
  change ((b.2 &&& l) &&& (2^n-1)) &&& (a.1 &&& (2^n-1)) = 0
  have e : ((b.2 &&& l) &&& (2^n-1)) &&& (a.1 &&& (2^n-1)) = (a.1 &&& b.2 &&& l) &&& (2^n-1) := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and]
    cases a.1.testBit j <;> cases b.2.testBit j <;> cases l.testBit j <;> simp
  rw [e, z, Nat.zero_and]

/-! ## Het geheel -/
noncomputable def quick (R : Rep) (w u : ℕ) (D : Masks.Data) (V : Doubles.Fields) (E : List ℕ) (m0 n0 : ℕ) : Bool :=
  force D.pool.length fun L => force (Nat.sub (Nat.pow 2 L) 1) fun F =>
  force (tab L (fun z => z.1.val) D.pool 0) fun PT => force (tab L (fun z => z.2.val) D.pool 0) fun CT =>
  both (cellsOK D.pool L F PT CT u) (both (linesOK R w V E m0 n0 u L F PT CT) (both (screenOK (Nat.add L 13) V)
    (force (Nat.mul 2 D.pairs) fun n => force (pk (Nat.succ L) (fun _ => 1) (List.range n)) fun o => force (Nat.shiftLeft o L) fun H =>
      force (pk (Nat.succ L) (row D F) (List.range n)) fun P =>
      both (boardOK D L F PT CT n o H P) (both (poolOK D F n) (both (sidesOK D w E L F PT CT n o H P) (meetOK D n))))))

/-- wie `quick` doorstaat, voldoet aan alles wat het lange woord nodig heeft -/
theorem quick_sound {R : Rep} {w : ℕ} {u : Shade} {D : Masks.Data} {V : Doubles.Fields} {E : List ℕ} {m0 n0 : ℕ}
    (listed : Stripe3.Listed (base R) R) (tr : ∀ M ∈ base R, M.card = 3)
    (ok : quick R w u.val D V E m0 n0 = true) :
    Works firstNine (base R) (colour w) ∧ ∃ P, LongBranches (base R) (colour w) u P := by
  simp only [quick, force_eq, both_iff] at ok
  obtain ⟨a, b, c, d, e, f, g⟩ := ok
  let L := D.pool.length
  have T : Tabs D.pool L (tab L (fun z => z.1.val) D.pool 0) (tab L (fun z => z.2.val) D.pool 0) := ⟨rfl, rfl, rfl⟩
  obtain ⟨sz, nd, hn, av⟩ := cells_sound T a
  obtain ⟨pr, dom, bas, ne, p1, p2, vb⟩ := lines_sound T hn b
  have nine : ∀ x : Fin 13, x ∈ firstNine → x.val < 9 := by decide +kernel
  have ho : Is (L+1) (List.range (2*D.pairs)) _ (fun _ => 1) := is_ones (by omega)
  have K : Lanes D L (2*D.pairs) _ _ _ := ⟨ho, is_top ho, Is.of (row D (2^L-1)) fun i _ => lt_top (row_lt i)⟩
  have scr := screen_sound (h := L+13) (V := V) (fun a ha => ⟨Nat.lt_of_lt_of_le (vb a ha).1
    (show 2^13 ≤ 2^(L+13) from Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.lt_of_lt_of_le (vb a ha).2 (Nat.pow_le_pow_right (by decide) (by omega))⟩) c
  have valid : Masks.check D w E = true := by
    simp only [Masks.check, Bool.and_eq_true]
    exact ⟨⟨board_sound T K nd (fun z hz => nine _ (hn z hz)) d, pool_sound rfl nd e⟩, sides_sound T K f, meet_sound g⟩
  exact ⟨Slim.proper_sound listed pr, D.pool.toFinset,
    Doubles.finish listed tr dom av (bas scr) nd sz (Doubles.manyFast ne p1 p2) valid rfl⟩
end EFL13M33Three.QuadNine.OddThree.LongRows.Quick
