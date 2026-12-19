module
public import EFL13.M33Three.QuartetOrbit
public import EFL13.Quick.TenTriple
/-!
# De lus over vier lijnen met getallen

Zelfde uitkomst als `segment`, `interval` en `checkedRow`, maar zonder zoeken in arrays.
-/
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFLQuick EFLQuick.Wide Lanes Least
namespace Quick

theorem pk_bit {w : Nat} {f : Nat → Nat} {k : Nat} (hk : k < w) : ∀ n a, (∀ x ∈ List.range' a n, f x < 2^w) → ∀ d < n,
    (pk w f (List.range' a n)).testBit (w*d+k) = (f (a+d)).testBit k := by
  intro n
  induction n with
  | zero => intro _ _ d hd; omega
  | succ n ih =>
    intro a hf d hd
    rw [List.range'_succ] at hf ⊢
    rw [pk_cons, low _ (hf a (by simp))]
    cases d with
    | zero => simp [hk]
    | succ d =>
      rw [ite_eq_right (by rw [Nat.mul_succ]; omega), show w*(d+1)+k-w = w*d+k by rw [Nat.mul_succ]; omega,
        ih (a+1) (fun x hx => hf x (by simp [hx])) d (by omega)]
      congr 1; congr 1; omega

theorem ones_bit {w : Nat} (w1 : 1 < 2^w) : ∀ n a j, (pk w (fun _ => 1) (List.range' a n)).testBit j = true → ∃ d < n, j = w*d := by
  intro n
  induction n with
  | zero => intro a j h; simp [pk] at h
  | succ n ih =>
    intro a j h
    rw [List.range'_succ, pk_cons, low _ w1] at h
    split at h
    · refine ⟨0, by omega, ?_⟩
      cases j with
      | zero => rfl
      | succ j => simp [Nat.testBit_succ] at h
    · obtain ⟨d, hd, e⟩ := ih (a+1) _ h
      exact ⟨d+1, by omega, by rw [Nat.mul_succ]; omega⟩

theorem tile_lt {w x : Nat} (hx : x < 2^w) : ∀ h, tile w h x < 2^(w*2^h)
  | 0 => by simpa [tile] using hx
  | h+1 => by
    have p := tile_lt hx h
    rw [tile, Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
    refine Nat.or_lt_two_pow (n := w*2^h + w*2^h) ?_ ?_ |>.trans_eq (Nat.pow_add ..)
    · exact Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right p (Nat.two_pow_pos _)
theorem tile_mul {w x : Nat} (hx : x < 2^w) (w0 : 1 < 2^w) : ∀ h, tile w h x = x * tile w h 1
  | 0 => by simp [tile]
  | h+1 => by
    have add (y : Nat) (hy : y < 2^w) : tile w (h+1) y = tile w h y * (2^(w*2^h) + 1) := by
      rw [tile]
      change tile w h y ||| (tile w h y <<< (w*2^h)) = _
      rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (tile_lt hy h)]; ring
    rw [add x hx, add 1 w0, tile_mul hx w0 h]; ring

theorem spread_of {x i k : Nat} : ∀ h, k < 2^h → x.testBit (i+k) = true → (spread h x).testBit i = true := by
  intro h
  induction h generalizing i k with
  | zero => intro hk hb; obtain rfl : k = 0 := by simpa using hk
            exact hb
  | succ h ih =>
    intro hk hb
    simp only [spread, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    by_cases lt : k < 2^h
    · exact Or.inl (ih lt hb)
    · right
      refine ih (i := 2^h+i) (k := k-2^h) (by rw [Nat.pow_succ] at hk; omega) ?_
      rwa [show 2^h+i+(k-2^h) = i+k by omega]

/-- de toets op vierde lijnen: in elke actieve strook blijft een plan over -/
noncomputable def par (W s H L T act pay base cut : Nat) (u : Lanes.Row) : Bool :=
  Bool.rec false ((fun q => Nat.beq (Nat.land (Nat.shiftRight (live H L (Nat.land (Nat.land (Nat.mul T base) pay) u.payload))
      (Nat.add (Nat.mul W cut) s)) q) q) (Nat.shiftRight (Nat.land act u.active) (Nat.mul W cut))) (Nat.ble (Nat.succ base) (Nat.pow 2 W))
noncomputable def tail4 (W s H L T act pay x y z cut : Nat) (u : Lanes.Row) : Bool :=
  Bool.rec (Bool.rec (par W s H L T act pay (Nat.land (Nat.land (Nat.sub x 1) (Nat.sub y 1)) (Nat.sub z 1)) cut u) true (Nat.beq z 0)) true (Nat.beq y 0)
noncomputable def inner (w f W s H L T act pay x cnt : Nat) : List Lanes.Row → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ => true) (fun _ r us A B cut => List.rec false (fun u us' _ =>
    Bool.rec false (r us' (Nat.shiftRight A w) (Nat.shiftRight B w) (Nat.add cut 1))
      (tail4 W s H L T act pay x (Nat.land A f) (Nat.land B f) cut u)) us) cnt
noncomputable def head0 (l : List Nat) : Nat := List.rec 0 (fun a _ _ => a) l
noncomputable def tail0 (l : List Nat) : List Nat := List.rec [] (fun _ t _ => t) l
noncomputable def early (a b : Nat) (es : List (Nat × List Nat)) : Bool :=
  anyL (fun e => (fun u v => Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Nat.ble (Nat.succ u) b) (Nat.beq v a))
    true (Bool.rec false (Nat.ble (Nat.succ v) b) (Nat.beq u a))) true (Nat.ble (Nat.succ v) a)) true (Nat.ble (Nat.succ u) a)) e.1 (head0 e.2)) es
noncomputable def next (es : List (Nat × List Nat)) : List (Nat × List Nat) :=
  List.rec [] (fun e _ r => (e.1, tail0 e.2) :: r) es
noncomputable def outer (w f W s H L T n a : Nat) (ua : Lanes.Row) (cnt : Nat) :
    List Nat → List Lanes.Row → List (Nat × List Nat) → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ _ => true) (fun _ r ms us es A b => List.rec false (fun B ms' _ => List.rec false (fun ub us' _ =>
    Bool.rec false (r ms' us' (next es) (Nat.shiftRight A w) (Nat.add b 1))
      (Bool.rec (Bool.rec (inner w f W s H L T (Nat.land ua.active ub.active) (Nat.land ua.payload ub.payload) (Nat.land A f)
          (Nat.sub n (Nat.add b 1)) us' (Nat.shiftRight A w) (Nat.shiftRight B (Nat.mul w (Nat.add b 1))) (Nat.add b 2))
        true (early a b es)) true (Nat.beq (Nat.land A f) 0))) us) ms) cnt

section
variable {h s n t T act pay : Nat} (hW : 2^h = s+1) (hT : T = tile (2^h) t 1)
include hW hT
theorem par_ok {r v u : Lanes.Row} {base cut : Nat} (hact : act = r.active &&& v.active) (hpay : pay = r.payload &&& v.payload)
    (sub : r.active &&& pk (2^h) (fun _ => 1) (List.range' 0 n) = r.active)
    (ok : par (2^h) s (Nat.mul (pk (2^h) (fun _ => 1) (List.range' 0 n)) (Nat.pow 2 s))
      (Nat.mul (pk (2^h) (fun _ => 1) (List.range' 0 n)) (Nat.sub (Nat.pow 2 s) 1)) T act pay base cut u = true) :
    parallel h t cut base r v u = true := by
  obtain ⟨p, q⟩ := and_rec ok
  have lt : base < 2^(2^h) := Nat.le_of_ble_eq_true p
  have ho : Is (s+1) (List.range' 0 n) (pk (s+1) (fun _ => 1) (List.range' 0 n)) (fun _ => 1) :=
    ⟨rfl, fun _ _ => Nat.one_lt_two_pow (by omega)⟩
  have pw := Nat.two_pow_pos (s+1)
  have w1 : 1 < 2^(2^h) := Nat.one_lt_two_pow (by omega)
  have q := Nat.eq_of_beq_eq_true q
  simp only [parallel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨lt, ?_⟩
  let X := T * base &&& pay &&& u.payload
  have hits : tile (2^h) t base &&& r.payload &&& v.payload &&& u.payload = X := by
    change _ = T * base &&& pay &&& u.payload
    rw [hT, hpay, tile_mul lt w1, Nat.mul_comm base, Nat.and_assoc _ r.payload]
  rw [hits]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases ai : ((r.active &&& v.active &&& u.active) >>> (2^h*cut)).testBit i with
  | false => simp
  | true =>
    rw [Bool.and_true]
    have bt := congrArg (·.testBit i) q
    have bt : ((live _ _ X >>> (2^h*cut+s)).testBit i && ((act &&& u.active) >>> (2^h*cut)).testBit i) =
      ((act &&& u.active) >>> (2^h*cut)).testBit i := (Nat.testBit_and ..).symm.trans bt
    rw [hact, ai, Bool.and_true, Nat.testBit_shiftRight] at bt
    rw [Nat.testBit_shiftRight] at ai ⊢
    -- de actieve bit staat onderaan een strook
    have ra : r.active.testBit (2^h*cut+i) = true := by
      rw [Nat.testBit_and, Nat.testBit_and] at ai
      simp only [Bool.and_eq_true] at ai; exact ai.1.1
    rw [← sub, Nat.testBit_and, Bool.and_eq_true] at ra
    have ones := ra.2
    rw [hW] at ones
    obtain ⟨d, dn, split⟩ := ones_bit (Nat.one_lt_two_pow (by omega)) n 0 _ ones
    have split : 2^h*cut+i = (s+1)*d := by rw [hW]; exact split
    have mask := fields_is (2^(s+1)-1) (by omega) X n (ho.const (2^(s+1)-1) (by omega))
    have lv := live_is ho mask
    have cut_live : live (Nat.mul (pk (2^h) (fun _ => 1) (List.range' 0 n)) (Nat.pow 2 s))
        (Nat.mul (pk (2^h) (fun _ => 1) (List.range' 0 n)) (Nat.sub (Nat.pow 2 s) 1)) X =
        live (Nat.mul (pk (s+1) (fun _ => 1) (List.range' 0 n)) (Nat.pow 2 s))
        (Nat.mul (pk (s+1) (fun _ => 1) (List.range' 0 n)) (Nat.sub (Nat.pow 2 s) 1))
        (Nat.land X (Nat.mul (pk (s+1) (fun _ => 1) (List.range' 0 n)) (2^(s+1)-1))) := by
      rw [hW]
      have two : 2^(s+1) = 2 * 2^s := by rw [Nat.pow_succ]; ring
      have ps := Nat.two_pow_pos s
      have below (c : Nat) (hc : c < 2^(s+1)) : Nat.mul (pk (s+1) (fun _ => 1) (List.range' 0 n)) c &&&
          Nat.mul (pk (s+1) (fun _ => 1) (List.range' 0 n)) (2^(s+1)-1) = Nat.mul (pk (s+1) (fun _ => 1) (List.range' 0 n)) c := by
        have a := (ho.const c hc).land (ho.const (2^(s+1)-1) (by omega))
        have b := ho.const c hc
        refine a.1.trans (Eq.trans ?_ b.1.symm)
        rw [show (fun _ : Nat => c &&& (2^(s+1)-1)) = fun _ => c from funext fun _ => by
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hc]]
      have bH := below (2^s) (by omega)
      have bL := below (2^s-1) (by omega)
      have gen : ∀ H L M : Nat, H &&& M = H → L &&& M = L → live H L X = live H L (X &&& M) := by
        intro H L M a b
        change (((X &&& L) + L) ||| X) &&& H = (((X &&& M &&& L) + L) ||| (X &&& M)) &&& H
        rw [Nat.and_assoc X M L, Nat.and_comm M L, b, Nat.and_or_distrib_right, Nat.and_or_distrib_right,
          Nat.and_assoc X M H, Nat.and_comm M H, a]
      exact gen _ _ _ bH bL
    have top : (2^h*cut+s+i) = (s+1)*d+s := by rw [← split]; omega
    have bt : (live _ _ X).testBit (2^h*cut+s+i) = true := bt
    rw [cut_live, top, lv.1, pk_bit (by omega) n 0 lv.2 d dn, Nat.zero_add] at bt
    have ne : (X >>> ((s+1)*d)) &&& (2^(s+1)-1) ≠ 0 := by
      intro z
      rw [ite_eq_left z] at bt; simp at bt
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero ne
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Nat.testBit_shiftRight, decide_eq_true_eq] at hj
    rw [split]
    exact spread_of h (by omega) hj.1
end

theorem inner_ok {w f W s H L T act pay x : Nat} : ∀ cnt us A B cut, inner w f W s H L T act pay x cnt us A B cut = true →
    ∀ d < cnt, ∃ u, us[d]? = some u ∧ tail4 W s H L T act pay x ((A >>> (w*d)) &&& f) ((B >>> (w*d)) &&& f) (cut+d) u = true := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ d hd; omega
  | succ cnt ih =>
    intro us A B cut ok d hd
    cases us with
    | nil => cases ok
    | cons u us =>
      obtain ⟨p, q⟩ := and_rec ok
      cases d with
      | zero => exact ⟨u, by simp, by simpa using p⟩
      | succ d =>
        obtain ⟨v, e, t⟩ := ih us _ _ _ q d (by omega)
        refine ⟨v, by simpa using e, ?_⟩
        have t : tail4 W s H L T act pay x (((A >>> w) >>> (w*d)) &&& f) (((B >>> w) >>> (w*d)) &&& f) (cut+1+d) v = true := t
        rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, show w + w*d = w*(d+1) by ring, show cut+1+d = cut+(d+1) by omega] at t
        exact t

def drops (d : Nat) (es : List (Nat × List Nat)) := es.map fun e => (e.1, e.2.drop d)
theorem drops_next (d : Nat) (es : List (Nat × List Nat)) : drops d (next es) = drops (d+1) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.1, (tail0 e.2).drop d) :: drops d (next es) = _ :: _
    rw [ih]
    congr 2
    cases e.2 with
    | nil => simp [tail0]
    | cons a l => simp [tail0]

theorem outer_ok {w f W s H L T n a : Nat} {ua : Lanes.Row} : ∀ cnt ms us es A b, outer w f W s H L T n a ua cnt ms us es A b = true →
    ∀ d < cnt, ∃ B ub, ms[d]? = some B ∧ us[d]? = some ub ∧ (((A >>> (w*d)) &&& f) = 0 ∨ early a (b+d) (drops d es) = true ∨
      inner w f W s H L T (ua.active &&& ub.active) (ua.payload &&& ub.payload) ((A >>> (w*d)) &&& f) (n-(b+d+1)) (us.drop (d+1))
        (A >>> (w*(d+1))) (B >>> (w*(b+d+1))) (b+d+2) = true) := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ d hd; omega
  | succ cnt ih =>
    intro ms us es A b ok d hd
    cases ms with
    | nil => cases ok
    | cons B ms =>
      cases us with
      | nil => cases ok
      | cons ub us =>
        obtain ⟨p, q⟩ := and_rec ok
        cases d with
        | zero =>
          refine ⟨B, ub, by simp, by simp, ?_⟩
          rcases or_rec p with p | p
          · left; simpa using Nat.eq_of_beq_eq_true p
          · rcases or_rec p with p | p
            · right; left; simpa [drops] using p
            · right; right
              simpa using p
        | succ d =>
          obtain ⟨B', ub', e, e', t⟩ := ih ms us _ _ _ q d (by omega)
          refine ⟨B', ub', by simpa using e, by simpa using e', ?_⟩
          have t : (((A >>> w) >>> (w*d)) &&& f) = 0 ∨ early a (b+1+d) (drops d (next es)) = true ∨
            inner w f W s H L T (ua.active &&& ub'.active) (ua.payload &&& ub'.payload) (((A >>> w) >>> (w*d)) &&& f) (n-(b+1+d+1)) (us.drop (d+1))
              ((A >>> w) >>> (w*(d+1))) (B' >>> (w*(b+1+d+1))) (b+1+d+2) = true := t
          rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, show w + w*d = w*(d+1) by ring, show w + w*(d+1) = w*(d+1+1) by ring,
            show b+1+d = b+(d+1) by omega, drops_next] at t
          simpa using t

theorem early_ok {a b : Nat} {ops : List Action} (h : early a b (drops b (ops.map fun r => (r.dest[a]!, r.dest.toList))) = true) :
    ops.any (earlier a b) = true := by
  obtain ⟨e, he, t⟩ := (anyL_iff _ _).mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  refine List.any_eq_true.mpr ⟨r, hr, decide_eq_true ?_⟩
  have hv : head0 (r.dest.toList.drop b) = r.dest[b]! := by
    have g : ∀ l : List Nat, head0 l = (l[0]?).getD 0 := by intro l; cases l <;> rfl
    rw [g, List.getElem?_drop, Nat.add_zero, Array.getElem?_toList, getElem!_def]
    cases r.dest[b]? <;> rfl
  have t : (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Nat.ble (Nat.succ r.dest[a]!) b) (Nat.beq (head0 (r.dest.toList.drop b)) a))
    true (Bool.rec false (Nat.ble (Nat.succ (head0 (r.dest.toList.drop b))) b) (Nat.beq r.dest[a]! a))) true
      (Nat.ble (Nat.succ (head0 (r.dest.toList.drop b))) a)) true (Nat.ble (Nat.succ r.dest[a]!) a) : Bool) = true := t
  rw [hv] at t
  rcases or_rec t with t | t
  · exact Or.inl (Nat.le_of_ble_eq_true t)
  rcases or_rec t with t | t
  · exact Or.inr (Or.inl (Nat.le_of_ble_eq_true t))
  rcases or_rec t with t | t
  · obtain ⟨x, y⟩ := and_rec t
    exact Or.inr (Or.inr (Or.inl ⟨Nat.eq_of_beq_eq_true x, Nat.le_of_ble_eq_true y⟩))
  · obtain ⟨x, y⟩ := and_rec t
    exact Or.inr (Or.inr (Or.inr ⟨Nat.eq_of_beq_eq_true x, Nat.le_of_ble_eq_true y⟩))

noncomputable def segGo (n h t : Nat) (m : Matrix) (rs : Array Lanes.Row) (ops : List Action) (a i j O : Nat) : Bool :=
  Bool.rec false (outer m.width (Nat.sub (Nat.pow 2 m.width) 1) (Nat.pow 2 h) (Nat.sub (Nat.pow 2 h) 1)
    (Nat.mul O (Nat.pow 2 (Nat.sub (Nat.pow 2 h) 1))) (Nat.mul O (Nat.sub (Nat.pow 2 (Nat.sub (Nat.pow 2 h) 1)) 1)) (tile (Nat.pow 2 h) t 1) n a rs[a]!
    (Nat.sub j i) (skip i m.rows.toList) (List.drop i rs.toList) (drops i (ops.map fun r => (r.dest[a]!, r.dest.toList)))
    (Nat.shiftRight m.rows[a]! (Nat.mul m.width i)) i) (Nat.beq (Nat.land rs[a]!.active O) rs[a]!.active)
end Quick

noncomputable def quickSegment (n h t : Nat) (m : Matrix) (rs : Array Lanes.Row) (ops : List Action) (a i j : Nat) : Bool :=
  Quick.segGo n h t m rs ops a i j (pk (Nat.pow 2 h) (fun _ => 1) (List.range' 0 n))

theorem segment_parts {n h t : Nat} {m : Matrix} {rs : Array Lanes.Row} {ops : List Action} {a i j : Nat}
    (ok : quickSegment n h t m rs ops a i j = true) : ∀ b ∈ List.range' i (j-i),
      ops.any (earlier a b) = true ∨ checkBlock n m rs h t a b = true := by
  obtain ⟨p, q⟩ := and_rec ok
  have p := Nat.eq_of_beq_eq_true p
  have hs : 2^h = (2^h-1)+1 := by have := Nat.two_pow_pos h; omega
  intro b hb
  have hb := List.mem_range'_1.mp hb
  obtain ⟨B, ub, e, e', t⟩ := Quick.outer_ok _ _ _ _ _ _ q (b-i) (by change b-i < j-i; omega)
  have bi : i+(b-i) = b := by omega
  rw [Quick.skip_eq, List.getElem?_drop, bi] at e
  rw [List.getElem?_drop, bi] at e'
  have eB : m.rows[b]! = B := by rw [getElem!_def, ← Array.getElem?_toList, e]
  have eu : rs[b]! = ub := by rw [getElem!_def, ← Array.getElem?_toList, e']
  have dd : Quick.drops (b-i) (Quick.drops i (ops.map fun r => (r.dest[a]!, r.dest.toList))) =
      Quick.drops b (ops.map fun r => (r.dest[a]!, r.dest.toList)) := by
    simp only [Quick.drops, List.map_map, Function.comp_def, List.drop_drop, bi]
  have sh (x d : Nat) : (x >>> (m.width*i)) >>> (m.width*d) = x >>> (m.width*(i+d)) := by
    rw [← Nat.shiftRight_add, ← Nat.mul_add]
  change ((m.rows[a]! >>> (m.width*i)) >>> (m.width*(b-i))) &&& (2^m.width-1) = 0 ∨ _ ∨ Quick.inner m.width (2^m.width-1) (2^h) (2^h-1) _ _ _
    (rs[a]!.active &&& ub.active) (rs[a]!.payload &&& ub.payload) (((m.rows[a]! >>> (m.width*i)) >>> (m.width*(b-i))) &&& (2^m.width-1)) (n-(i+(b-i)+1))
    _ ((m.rows[a]! >>> (m.width*i)) >>> (m.width*(b-i+1))) (B >>> (m.width*(i+(b-i)+1))) (i+(b-i)+2) = true at t
  rw [sh, sh, bi, show i+(b-i+1) = b+1 by omega, dd, List.drop_drop, show i+(b-i+1) = b+1 by omega] at t
  rcases t with t | t | t
  · right
    refine List.all_eq_true.mpr fun c _ => ?_
    have : entry m a b = none := by simp only [entry, t, ite_true]
    simp only [checkTail, this]
  · exact Or.inl (Quick.early_ok t)
  · right
    refine List.all_eq_true.mpr fun c hc => ?_
    have hc := List.mem_range'_1.mp hc
    obtain ⟨u, ev, r⟩ := Quick.inner_ok _ _ _ _ _ t (c-(b+1)) (by omega)
    have ci : b+1+(c-(b+1)) = c := by omega
    rw [List.getElem?_drop, ci] at ev
    have ew : rs[c]! = u := by rw [getElem!_def, ← Array.getElem?_toList, ev]
    rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, ← Nat.mul_add, ci, show b+2+(c-(b+1)) = c+1 by omega] at r
    cases x : entry m a b with
    | none => simp only [checkTail, x]
    | some x1 =>
      cases y : entry m a c with
      | none => simp only [checkTail, x, y]
      | some y1 =>
        cases z : entry m b c with
        | none => simp only [checkTail, x, y, z]
        | some z1 =>
          simp only [checkTail, x, y, z]
          have get {i j v : Nat} (e : entry m i j = some v) : (m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1) ≠ 0 ∧
              ((m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1)) - 1 = v := by
            simp only [entry] at e
            split at e
            · cases e
            · rename_i ne; exact ⟨ne, Option.some.inj e⟩
          obtain ⟨_, gx⟩ := get x
          obtain ⟨ny, gy⟩ := get y
          obtain ⟨nz, gz⟩ := get z
          rw [eB] at nz gz
          rcases or_rec r with r | r
          · exact absurd (Nat.eq_of_beq_eq_true r) ny
          rcases or_rec r with r | r
          · exact absurd (Nat.eq_of_beq_eq_true r) nz
          have r : Quick.par (2^h) (2^h-1) _ _ _ (rs[a]!.active &&& ub.active) (rs[a]!.payload &&& ub.payload)
            ((((m.rows[a]! >>> (m.width*b)) &&& (2^m.width-1)) - 1) &&& (((m.rows[a]! >>> (m.width*c)) &&& (2^m.width-1)) - 1) &&&
              (((B >>> (m.width*c)) &&& (2^m.width-1)) - 1)) (c+1) u = true := r
          rw [gx, gy, gz] at r
          rw [eu, ew]
          exact Quick.par_ok hs rfl rfl rfl p r

theorem segment_of_quick {n h t : Nat} {m : Matrix} {rs : Array Lanes.Row} {ops : List Action} {a i j : Nat}
    (ok : quickSegment n h t m rs ops a i j = true) : segment n h t m rs ops a i j = true :=
  List.all_eq_true.mpr fun b hb => Bool.or_eq_true_iff.mpr (segment_parts ok b hb)

theorem interval_of_quick {n h t : Nat} {m : Matrix} {rs : Array Lanes.Row} {a i j : Nat}
    (ok : quickSegment n h t m rs [] a i j = true) : interval n h t m rs a i j = true :=
  List.all_eq_true.mpr fun b hb => (segment_parts ok b hb).resolve_left (by simp)

/-! ## `checkedRow` -/
noncomputable def Quick.agree (w f W F : Nat) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ => true) (fun _ r v a p => Bool.rec false (r (Nat.shiftRight v w) (Nat.shiftRight a W) (Nat.shiftRight p W))
    (Bool.rec (Bool.rec false (Nat.beq (Nat.land p F) (Nat.sub (Nat.land v f) 1)) (Nat.beq (Nat.land a 1) 1)) true (Nat.beq (Nat.land v f) 0))) n
noncomputable def quickChecked (n h : Nat) (m : Matrix) (rs : Array Lanes.Row) (i : Nat) : Bool :=
  Quick.agree m.width (Nat.sub (Nat.pow 2 m.width) 1) (Nat.pow 2 h) (Nat.sub (Nat.pow 2 (Nat.pow 2 h)) 1) n m.rows[i]! rs[i]!.active rs[i]!.payload

theorem Quick.agree_ok {w f W F : Nat} : ∀ n v a p, Quick.agree w f W F n v a p = true → ∀ d < n,
    (v >>> (w*d)) &&& f = 0 ∨ ((a >>> (W*d)) &&& 1 = 1 ∧ (p >>> (W*d)) &&& F = ((v >>> (w*d)) &&& f) - 1) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ d hd; omega
  | succ n ih =>
    intro v a p ok d hd
    obtain ⟨x, y⟩ := and_rec ok
    cases d with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      rcases or_rec x with x | x
      · exact Or.inl (Nat.eq_of_beq_eq_true x)
      · obtain ⟨x, z⟩ := and_rec x
        exact Or.inr ⟨Nat.eq_of_beq_eq_true x, Nat.eq_of_beq_eq_true z⟩
    | succ d =>
      have t := ih _ _ _ y d (by omega)
      have t : ((v >>> w) >>> (w*d)) &&& f = 0 ∨ (((a >>> W) >>> (W*d)) &&& 1 = 1 ∧ ((p >>> W) >>> (W*d)) &&& F = (((v >>> w) >>> (w*d)) &&& f) - 1) := t
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, ← Nat.shiftRight_add, show w + w*d = w*(d+1) by ring, show W + W*d = W*(d+1) by ring] at t
      exact t

theorem checkedRow_of_quick {n h : Nat} {m : Matrix} {rs : Array Lanes.Row} {i : Nat} (ok : quickChecked n h m rs i = true) :
    checkedRow n h m rs i = true := by
  refine List.all_eq_true.mpr fun j hj => ?_
  have t := Quick.agree_ok _ _ _ _ ok j (List.mem_range.mp hj)
  have t : (m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1) = 0 ∨ ((rs[i]!.active >>> (2^h*j)) &&& 1 = 1 ∧
    (rs[i]!.payload >>> (2^h*j)) &&& (2^(2^h)-1) = ((m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1)) - 1) := t
  by_cases z : (m.rows[i]! >>> (m.width*j)) &&& (2^m.width-1) = 0
  · simp only [agrees, entry, z, ite_true]
  · obtain ⟨x, y⟩ := t.resolve_left z
    simp only [agrees, entry, z, ite_false, y, beq_self_eq_true, Bool.and_true]
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, x]; rfl
end EFL13M33Three.Triangle.Packed
