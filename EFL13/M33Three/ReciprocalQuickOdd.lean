module
public import EFL13.M33Three.ReciprocalQuickBase
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
/-!
# Snelle controle van een blok uit de Odd-tabellen

`fastPart3` controleert hetzelfde als `part`. Woorden, centra en rijmaskers staan elk in één getal, zodat
opzoeken een schuif is. De dekking staat per rij van `d` in een strook met alle rijen van `c`.
-/
@[expose] public section
namespace EFL13M33Three.QuadNine.OddFour.Tables
open Finset LL NineRows OddThree.OrbitRows EFLLanes EFLQuick
open EFLOuter (img digit)
open OddTwo.Small (col)
open Bundles (unionBits common scatter)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

/-- een lijst getallen, elk afgekapt op `W` bits -/
noncomputable def tabel (W : ℕ) (l : List ℕ) : ℕ := whole W (cut W) 10 l fun x => x
theorem tabel_get {W k : ℕ} {l : List ℕ} (h : lane W (tabel W l) k ≠ 0) :
    ∃ hk : k < l.length, lane W (tabel W l) k = cut W l[k] := by
  rw [tabel, whole_eq] at h ⊢
  by_cases hk : k < l.length
  · exact ⟨hk, pk_get (cut W) l k hk fun _ _ => cut_lt W _⟩
  · exact absurd (pk_out (cut W) l k (by omega) fun _ _ => cut_lt W _) h

theorem fetch_hit {f : ℕ → ℕ} : ∀ {l : List ℕ} {i k : ℕ} (hk : k < l.length), l[k] ≠ 0 → Memo.fetch f i l k = l[k] - 1
  | x :: l, i, 0, _, h => by
    have h : x ≠ 0 := h
    rw [Memo.fetch, ite_eq_right h]; rfl
  | x :: l, i, k+1, hk, h => by
    rw [Memo.fetch]; exact fetch_hit (by simpa using hk) h

/-- de waarde onder sleutel `k`: `k` moet in de tabel staan en het masker moet binnen `n` bits passen -/
noncomputable def get (n T k : ℕ) (c : ℕ → Bool) : Bool :=
  force (lane (Nat.add n 2) T k) fun x => both (Nat.ble 1 x) (both (Nat.ble x (Nat.pow 2 n)) (force (Nat.pred x) c))
theorem get_ok {f : ℕ → ℕ} {l : List ℕ} {n k : ℕ} {c : ℕ → Bool} (big : ∀ x ∈ l, x < 2^(n+2))
    (h : get n (tabel (n+2) l) k c = true) : Memo.fetch f 0 l k < 2^n ∧ c (Memo.fetch f 0 l k) = true := by
  simp only [get, force_eq, both_iff] at h
  obtain ⟨a, b, d⟩ := h
  have a := Nat.le_of_ble_eq_true a
  have b : lane (n+2) (tabel (n+2) l) k ≤ 2^n := Nat.le_of_ble_eq_true b
  obtain ⟨hk, e⟩ := tabel_get (W := n+2) (l := l) (k := k) (by
    change lane (n+2) _ k ≠ 0
    have a : 1 ≤ lane (n+2) (tabel (n+2) l) k := a
    omega)
  have small : cut (n+2) l[k] = l[k] := by
    change l[k] &&& (2^(n+2)-1) = l[k]
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (big _ (List.getElem_mem hk))
  rw [small] at e
  have a : 1 ≤ lane (n+2) (tabel (n+2) l) k := a
  have nz : l[k] ≠ 0 := by omega
  have v := fetch_hit (f := f) (i := 0) hk nz
  have d : c (Nat.pred (lane (n+2) (tabel (n+2) l) k)) = true := d
  rw [e] at d b
  rw [v]
  exact ⟨by omega, d⟩

/-! ## Het voorblad -/
/-- beeld van een lijn onder een puntafbeelding -/
noncomputable def imgQ (code m : ℕ) : ℕ :=
  orBits (fun i => Nat.pow 2 (Nat.mod (Nat.land (Nat.shiftRight code (Nat.mul 4 i)) 15) 13)) 13 m
theorem imgQ_eq {code m : ℕ} (hm : m < 8192) : imgQ code m = img code m := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Bool.eq_iff_iff, imgQ, orBits_bit (show m < 2^13 from hm), img, EFLOuter.testBit_imgAux]
  have e (i : ℕ) : Nat.mod (Nat.land (Nat.shiftRight code (Nat.mul 4 i)) 15) 13 = digit code i := by
    change ((code >>> (4*i)) &&& (2^4-1)) % 13 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, ?_, hi, ?_⟩
    · by_contra no
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2^13 from hm) (Nat.pow_le_pow_right (by decide) (by omega)))] at hi
      cases hi
    · rw [e] at h
      have h : (2^(digit code i)).testBit j = true := h
      rwa [Nat.testBit_two_pow, decide_eq_true_eq] at h
  · rintro ⟨i, _, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [e, h]; exact Nat.testBit_two_pow_self

/-- leesplaatsen voor één puntafbeelding: 16 bits per lijn van `t` -/
noncomputable def spots (t : Rep) (code : ℕ) : ℕ := pk 16 (fun m => imgQ code m) t
noncomputable def spotsOK (t : Rep) (backs : List ℕ) : Bool :=
  both (all (fun m => Nat.ble (Nat.succ m) 8192) t) (all (fun code => all (fun m => Nat.ble (Nat.succ (imgQ code m)) 512) t) backs)

/-- de kleuren van `t` zijn verschillend en geen daarvan zit in `acc` -/
noncomputable def walk (w : ℕ) : Rep → ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) (fun _ _ r s acc =>
    force (Nat.pow 2 (Nat.mod (Nat.land (Nat.shiftRight w (Nat.mul 4 (Nat.land s 65535))) 15) 9)) fun b =>
      both (Nat.beq (Nat.land acc b) 0) (force (Nat.shiftRight s 16) fun s => force (Nat.lor acc b) fun acc => r s acc))

theorem walk_ok {w code : ℕ} : ∀ {t : Rep} {acc : ℕ}, (∀ m ∈ t, imgQ code m < 512) →
    walk (cut 2100 w) t (spots t code) acc = true →
    (∀ m ∈ t, acc.testBit (col w (imgQ code m)).val = false) ∧
      ∀ m ∈ t, ∀ n ∈ t, m = n ∨ col w (imgQ code m) ≠ col w (imgQ code n)
  | [], acc, _, _ => by simp
  | a :: t, acc, small, h => by
    have ha := small a (by simp)
    have low : Nat.land (spots (a :: t) code) 65535 = imgQ code a := by
      change (pk 16 (fun m => imgQ code m) (a :: t)) &&& (2^16-1) = _
      rw [pk_cons, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hi : Nat.shiftRight (spots (a :: t) code) 16 = spots t code := by
      change (pk 16 (fun m => imgQ code m) (a :: t)) >>> 16 = pk 16 _ t
      rw [pk_cons, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have cv : Nat.mod (Nat.land (Nat.shiftRight (cut 2100 w) (Nat.mul 4 (imgQ code a))) 15) 9 = (col w (imgQ code a)).val := by
      change (((w &&& (2^2100-1)) >>> (4*imgQ code a)) &&& 15) % 9 = ((w >>> (4*imgQ code a)) % 16) % 9
      congr 1
      rw [show (16:ℕ) = 2^4 from rfl, ← Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and,
        Nat.testBit_two_pow_sub_one, show (15:ℕ) = 2^4-1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 4
      · rw [decide_eq_true (show 4*imgQ code a+j < 2100 by omega), Bool.and_true]
      · simp [hj]
    change (force (Nat.pow 2 (Nat.mod (Nat.land (Nat.shiftRight (cut 2100 w) (Nat.mul 4 (Nat.land (spots (a :: t) code) 65535))) 15) 9)) fun b =>
      both (Nat.beq (Nat.land acc b) 0) (force (Nat.shiftRight (spots (a :: t) code) 16) fun s => force (Nat.lor acc b) fun acc =>
        walk (cut 2100 w) t s acc)) = true at h
    rw [low, hi, cv] at h
    simp only [force_eq, both_iff] at h
    obtain ⟨z, h⟩ := h
    have z : acc &&& 2^(col w (imgQ code a)).val = 0 := eq_beq z
    obtain ⟨p, q⟩ := walk_ok (fun m hm => small m (by simp [hm])) h
    have za : acc.testBit (col w (imgQ code a)).val = false := by
      have := congrArg (fun n : ℕ => n.testBit (col w (imgQ code a)).val) z
      simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
    have p' : ∀ m ∈ t, acc.testBit (col w (imgQ code m)).val = false ∧ col w (imgQ code a) ≠ col w (imgQ code m) := by
      intro m hm
      have := p m hm
      change (acc ||| 2^(col w (imgQ code a)).val).testBit _ = false at this
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, decide_eq_false_iff_not] at this
      exact ⟨this.1, fun e => this.2 (by rw [e])⟩
    constructor
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact za
      · exact (p' m hm).1
    · intro m hm n hn
      rcases List.mem_cons.mp hm with rfl | hm'
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact .inl rfl
        · exact .inr (p' n hn).2
      · rcases List.mem_cons.mp hn with hn | hn
        · subst hn; exact .inr (p' m hm').2.symm
        · exact q m hm' n hn

/-- woord en centrum samen: centrum in de onderste vier bits -/
def wordOf (e : ℕ × Shade) : ℕ := Nat.add (Nat.mul 16 (cut 2100 e.1)) e.2.val
noncomputable def flagQ (t : Rep) (np nb Sh PW k : ℕ) : Bool :=
  both (Nat.ble (Nat.succ (Nat.div k nb)) np)
    (force (lane 2104 PW (Nat.div k nb)) fun e => force (Nat.shiftRight e 4) fun w => force (Nat.pow 2 (Nat.land e 15)) fun c =>
      force (lane (Nat.mul 16 t.length) Sh (Nat.mod k nb)) fun s => walk w t s c)

variable {r : Rep} (K : Slim.Kit r)
theorem spots_lt {t : Rep} {code : ℕ} (small : ∀ m ∈ t, imgQ code m < 512) : spots t code < 2^(16*t.length) := by
  unfold spots
  induction t with
  | nil => simp [pk_nil]
  | cons a t ih =>
    have := ih fun m hm => small m (by simp [hm])
    have ha := small a (by simp)
    rw [pk_cons, List.length_cons, Nat.mul_add, Nat.add_comm (16*t.length), Nat.pow_add]
    have := Nat.mul_le_mul_left (2^16) (show pk 16 (fun m => imgQ code m) t + 1 ≤ 2^(16*t.length) from this)
    omega

theorem flag_ok' {t : Rep} {k : ℕ} (a : ∀ m ∈ t, m < 8192) (b : ∀ c ∈ K.backs, ∀ m ∈ t, imgQ c m < 512)
    (ok : flagQ t K.palette.length K.backs.length (pk (16*t.length) (spots t) K.backs) (pk 2104 wordOf K.palette) k = true) :
    K.flag t k = true := by
  obtain ⟨p, q⟩ := both_iff.mp ok
  have p : k / K.backs.length < K.palette.length := Nat.le_of_ble_eq_true p
  have pos := K.pos
  simp only [force_eq] at q
  let i := k / K.backs.length
  have hj : k % K.backs.length < K.backs.length := Nat.mod_lt _ pos
  have wl : ∀ e ∈ K.palette, wordOf e < 2^2104 := by
    intro e _
    have h1 := cut_lt 2100 e.1
    have h2 := e.2.isLt
    change 16 * cut 2100 e.1 + e.2.val < 2^2104
    have e3 : (2:ℕ)^2104 = 16 * 2^2100 := by rw [show 2104 = 4 + 2100 from rfl, Nat.pow_add]
    rw [e3]; omega
  have w1 : lane 2104 (pk 2104 wordOf K.palette) (Nat.div k K.backs.length) = wordOf K.palette[i] := pk_get wordOf K.palette i p wl
  have s1 : lane (Nat.mul 16 t.length) (pk (16*t.length) (spots t) K.backs) (Nat.mod k K.backs.length) = spots t (K.backs[k % K.backs.length]) :=
    pk_get (spots t) K.backs _ hj fun c hc => spots_lt (b c hc)
  rw [w1, s1] at q
  have en : K.entry (K.index k) = K.palette[i] := by
    change K.palette[i]?.getD (0,0) = _
    rw [List.getElem?_eq_getElem p]; rfl
  have co : K.code k = K.backs[k % K.backs.length] := rfl
  have e1 : Nat.shiftRight (wordOf K.palette[i]) 4 = cut 2100 K.palette[i].1 := by
    change (16 * cut 2100 K.palette[i].1 + K.palette[i].2.val) >>> 4 = _
    have := K.palette[i].2.isLt
    rw [Nat.shiftRight_eq_div_pow]; omega
  have e2 : Nat.land (wordOf K.palette[i]) 15 = K.palette[i].2.val := by
    change (16 * cut 2100 K.palette[i].1 + K.palette[i].2.val) &&& (2^4-1) = _
    have := K.palette[i].2.isLt
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [e1, e2] at q
  obtain ⟨x, y⟩ := walk_ok (b _ (List.getElem_mem hj)) q
  have pt (m : ℕ) (hm : m ∈ t) : K.paint k m = col K.palette[i].1 (imgQ K.backs[k % K.backs.length] m) := by
    rw [Slim.Kit.paint, en, co, imgQ_eq (a m hm)]
  simp only [Slim.Kit.flag, Slim.Kit.quick, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, fun m hm => ⟨⟨a m hm, ?_⟩, fun n hn => ?_⟩⟩
  · have := (Nat.div_lt_iff_lt_mul pos).mp p
    exact this
  · rw [pt m hm, en]
    intro e
    have := x m hm
    have z : (2^K.palette[i].2.val).testBit (col K.palette[i].1 (imgQ K.backs[k % K.backs.length] m)).val = false := this
    rw [e, Nat.testBit_two_pow_self] at z; cases z
  · rw [pt m hm, pt n hn]; exact y m hm n hn
theorem flag_ok {t : Rep} {k : ℕ} (sp : spotsOK t K.backs = true)
    (ok : flagQ t K.palette.length K.backs.length (pk (16*t.length) (spots t) K.backs) (pk 2104 wordOf K.palette) k = true) :
    K.flag t k = true := by
  obtain ⟨a, b⟩ := both_iff.mp sp
  exact flag_ok' K (fun m hm => Nat.le_of_ble_eq_true (all_iff.mp a m hm))
    (fun c hc m hm => Nat.le_of_ble_eq_true (all_iff.mp (all_iff.mp b c hc) m hm)) ok

/-! ## Dekking -/
structure Tafel (K : Slim.Kit r) (data : ℕ → List ℕ) (n m T : ℕ) : Prop where
  big : ∀ x ∈ data n, x < 2^(m+2)
  eq : T = tabel (m+2) (data n)
variable {K} {data : ℕ → List ℕ}
theorem Tafel.get {n m T k : ℕ} {c : ℕ → Bool} (H : Tafel K data n m T) (h : Tables.get m T k c = true) :
    cached K data n k < 2^m ∧ c (cached K data n k) = true := by
  rw [H.eq] at h; exact get_ok H.big h

noncomputable def groupQ (fl : ℕ → Bool) (nb nc nd Tb Tc Td M O Full : ℕ) (c : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool :=
  List.rec (fun U A => both (Nat.beq U Full) (c A)) (fun k _ rec U A => both (fl k)
    (get nd Td k fun d => get nc Tc k fun x => get nb Tb k fun y =>
      force (Nat.lor U (Nat.mul (diag M O d) x)) fun U => force (Nat.land A y) fun A => rec U A))

theorem group_ok {fl : ℕ → Bool} {b c d nb nc nd Tb Tc Td : ℕ} {t : Rep} (le : nd ≤ nc)
    (hf : ∀ k, fl k = true → K.flag t k = true) (hB : Tafel K data b nb Tb) (hC : Tafel K data c nc Tc) (hD : Tafel K data d nd Td)
    {f : ℕ → Bool} : ∀ (g : List ℕ) (U A : ℕ) (u : ℕ → ℕ), Is (nc+1) (List.range nd) U u → (∀ j ∈ List.range nd, u j < 2^nc) → A < 2^nb →
    groupQ fl nb nc nd Tb Tc Td (pk nc (fun _ => 1) (List.range nd)) (pk (nc+1) (fun _ => 1) (List.range nd))
      (Nat.mul (pk (nc+1) (fun _ => 1) (List.range nd)) (2^nc-1)) f g U A = true →
    (∀ k ∈ g, K.flag t k = true ∧ cached K data c k < 2^nc ∧ cached K data d k < 2^nd) ∧
      f (A &&& common (cached K data b) nb g) = true ∧
      ∀ i < nc, ∀ j < nd, (u j).testBit i = true ∨ ∃ k ∈ g, (cached K data c k).testBit i = true ∧ (cached K data d k).testBit j = true
  | [], U, A, u, hU, hu, hA, h => by
    obtain ⟨a, b'⟩ := both_iff.mp h
    have e := hU.eq ((is_ones (by omega : 0 < nc+1)).const (2^nc-1) (lt_top (full_lt nc))) (eq_beq a)
    refine ⟨by simp, ?_, fun i hi j hj => ?_⟩
    · change f (A &&& (2^nb-1)) = true
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hA]; exact b'
    · left; rw [e j (List.mem_range.mpr hj), Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  | k :: g, U, A, u, hU, hu, hA, h => by
    obtain ⟨a, h⟩ := both_iff.mp h
    obtain ⟨dl, h⟩ := hD.get h
    obtain ⟨cl, h⟩ := hC.get h
    obtain ⟨bl, h⟩ := hB.get h
    rw [force_eq, force_eq] at h
    have dg := (diag_is le dl).mul (cached K data c k) (fun j _ => by
      split
      · rw [Nat.one_mul]; exact lt_top cl
      · rw [Nat.zero_mul]; exact Nat.two_pow_pos _)
    obtain ⟨x, y, z⟩ := group_ok le hf hB hC hD g _ _ _ (hU.lor dg) (fun j hj => Nat.or_lt_two_pow (hu j hj) (by
      split
      · rw [Nat.one_mul]; exact cl
      · rw [Nat.zero_mul]; exact Nat.two_pow_pos _)) (Nat.lt_of_le_of_lt Nat.and_le_left hA) h
    refine ⟨?_, ?_, fun i hi j hj => ?_⟩
    · intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact ⟨hf _ a, cl, dl⟩
      · exact x k' hk'
    · rw [common, ← Nat.and_assoc]; exact y
    · rcases z i hi j hj with q | ⟨k', hk', q⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at q
        rcases q with q | q
        · exact .inl q
        · right
          split at q
          · rename_i dj; rw [Nat.one_mul] at q; exact ⟨k, by simp, q, dj⟩
          · rw [Nat.zero_mul] at q; simp at q
      · exact .inr ⟨k', by simp [hk'], q⟩

/-! ## Terug naar de oude vorm -/
theorem spread_bit {w : ℕ} : ∀ (n x v : ℕ), v < 2^w → v * Memo.spread w n x < 2^(w*n) ∧
    ∀ a b, b < w → a < n → (v * Memo.spread w n x).testBit (w*a+b) = (x.testBit a && v.testBit b)
  | 0, x, v, _ => by simp [Memo.spread]
  | n+1, x, v, hv => by
    obtain ⟨lt, ih⟩ := spread_bit n (x/2) v hv
    have e : v * Memo.spread w (n+1) x = 2^w * (v * Memo.spread w n (x/2)) + v * (x % 2) := by rw [Memo.spread]; ring
    have sm : v * (x%2) < 2^w := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [h, Nat.mul_zero]; exact Nat.two_pow_pos w
      · rw [h, Nat.mul_one]; exact hv
    refine ⟨?_, fun a b hb ha => ?_⟩
    · rw [e, Nat.mul_add, Nat.mul_one, Nat.add_comm (w*n), Nat.pow_add]
      have := Nat.mul_le_mul_left (2^w) (show v * Memo.spread w n (x/2) + 1 ≤ 2^(w*n) from lt)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · rw [e, Nat.testBit_two_pow_mul_add _ sm]
      cases a with
      | zero =>
        rw [Nat.mul_zero, Nat.zero_add, ite_eq_left hb, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      | succ a =>
        have h1 : ¬ w*(a+1)+b < w := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [ite_eq_right h1, show w*(a+1)+b-w = w*a+b by rw [Nat.mul_add, Nat.mul_one]; omega, ih a b hb (by omega), ← Nat.testBit_succ]
theorem stride_bit {w n x v : ℕ} (hx : x < 2^n) (hv : v < 2^w) : v * Memo.stride w n x < 2^(w*n) ∧
    ∀ a b, b < w → a < n → (v * Memo.stride w n x).testBit (w*a+b) = (x.testBit a && v.testBit b) := by
  unfold Memo.stride
  split
  · rename_i h1
    subst h1
    have ex : ∀ n x, x < 2^n → Memo.spread 1 n x = x := by
      intro n; induction n with
      | zero => intro x hx; rw [show x = 0 by simpa using hx]; rfl
      | succ n ih => intro x hx; rw [Memo.spread, ih _ (by rw [Nat.pow_succ] at hx; omega)]; omega
    have := spread_bit n x v hv
    rwa [ex n x hx] at this
  · exact spread_bit n x v hv

theorem union_full {f : ℕ → ℕ} {g : List ℕ} {n m : ℕ} (lt : ∀ k ∈ g, f k < 2^(n*m))
    (all : ∀ i < m, ∀ j < n, ∃ k ∈ g, (f k).testBit (n*i+j) = true) : unionBits f g = 2^(n*m) - 1 := by
  have ub : unionBits f g < 2^(n*m) := by
    clear all
    induction g with
    | nil => exact Nat.two_pow_pos _
    | cons k g ih => exact Nat.or_lt_two_pow (lt k (by simp)) (ih fun q hq => lt q (by simp [hq]))
  have bit (p k : ℕ) (hk : k ∈ g) (h : (f k).testBit p = true) : (unionBits f g).testBit p = true := by
    clear all lt ub
    induction g with
    | nil => cases hk
    | cons a g ih =>
      rw [unionBits, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inl h
      · exact .inr (ih hk)
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hp : p < n*m
  · have pos : 0 < n := by rcases Nat.eq_zero_or_pos n with z | z; · subst z; simp at hp
                           · exact z
    obtain ⟨k, hk, h⟩ := all (p/n) ((Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm] at hp)) (p%n) (Nat.mod_lt _ pos)
    rw [Nat.div_add_mod] at h
    rw [bit p k hk h]; exact (decide_eq_true hp).symm
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ub (Nat.pow_le_pow_right (by decide) (by omega))), decide_eq_false hp]

/-! ## Het blok -/
noncomputable def groupsQ (fl : ℕ → Bool) (nb nc nd Tb Tc Td M O Full z : ℕ) : List (List ℕ) → ℕ → Bool :=
  List.rec (fun Z => Nat.beq Z z) (fun g _ rec Z => groupQ fl nb nc nd Tb Tc Td M O Full (fun A => force (Nat.lor Z A) rec) g 0 (Nat.sub (Nat.pow 2 nb) 1))


/-! ## Dezelfde controle met tabellen die één keer per familie zijn nagerekend -/
noncomputable def palOK (pal : List (ℕ × Shade)) (np PW : ℕ) : Bool := both (Nat.beq pal.length np) (Nat.beq (whole 2104 wordOf 10 pal fun x => x) PW)
structure Vast (K : Slim.Kit r) (np nk PW : ℕ) : Prop where
  np : K.palette.length = np
  nk : K.backs.length = nk
  pw : pk 2104 wordOf K.palette = PW
theorem vast_ok {np nk PW : ℕ} (h : K.backs.length = nk) (ok : palOK K.palette np PW = true) : Vast K np nk PW := by
  obtain ⟨a, b⟩ := both_iff.mp ok
  rw [whole_eq] at b
  exact ⟨eq_beq a, h, eq_beq b⟩
noncomputable def tafOK (l : List ℕ) (m T : ℕ) : Bool := both (all (fun x => Nat.ble (Nat.succ x) (Nat.pow 2 (Nat.add m 2))) l) (Nat.beq (tabel (Nat.add m 2) l) T)
theorem taf_ok {n m T : ℕ} (ok : tafOK (data n) m T = true) : Tafel K data n m T := by
  obtain ⟨a, b⟩ := both_iff.mp ok
  exact ⟨fun x hx => Nat.le_of_ble_eq_true (all_iff.mp a x hx), (eq_beq b).symm⟩

theorem groups_ok {b c d nb nc nd Tb Tc Td z : ℕ} {t : Rep} {fl : ℕ → Bool} (hb : (rows r b).length = nb) (hc : (rows r c).length = nc) (hd : (rows r d).length = nd)
    (le : nd ≤ nc) (hf : ∀ k, fl k = true → K.flag t k = true) (lb : Tafel K data b nb Tb) (lc : Tafel K data c nc Tc) (ld : Tafel K data d nd Td)
    {gs : List (List ℕ)} (ok : groupsQ fl nb nc nd Tb Tc Td (pk nc (fun _ => 1) (List.range nd))
      (pk (nc+1) (fun _ => 1) (List.range nd)) (Nat.mul (pk (nc+1) (fun _ => 1) (List.range nd)) (2^nc-1)) z gs 0 = true) : part K data b c d t gs z = true := by
  have key : ∀ (gs : List (List ℕ)) (Z : ℕ), groupsQ fl nb nc nd Tb Tc Td (pk nc (fun _ => 1) (List.range nd))
      (pk (nc+1) (fun _ => 1) (List.range nd)) (Nat.mul (pk (nc+1) (fun _ => 1) (List.range nd)) (2^nc-1)) z gs Z = true →
      (gs.all fun g => g.all (K.flag t) && unionBits (fun k => cached K data d k * Memo.stride nd nc (cached K data c k)) g == 2^(nd*nc)-1) = true ∧
      Z ||| unionBits (common (cached K data b) nb) gs = z := by
    intro gs
    induction gs with
    | nil => intro Z h; exact ⟨rfl, by rw [unionBits, Nat.or_zero]; exact eq_beq h⟩
    | cons g gs ih =>
      intro Z h
      obtain ⟨x, y, w⟩ := group_ok (f := fun A => force (Nat.lor Z A) _) le hf lb lc ld g 0 (2^nb-1) (fun _ => 0)
        (zero_is _) (fun _ _ => Nat.two_pow_pos _) (full_lt nb) h
      rw [force_eq] at y
      obtain ⟨p, q⟩ := ih _ y
      have cm : (2^nb-1) &&& common (cached K data b) nb g = common (cached K data b) nb g := by
        clear h x y w p q ih
        induction g with
        | nil => exact Nat.and_self _
        | cons k g ih => rw [common, ← Nat.and_assoc, Nat.and_comm (2^nb-1), Nat.and_assoc, ih]
      constructor
      · simp only [List.all_cons, Bool.and_eq_true] at p ⊢
        refine ⟨⟨List.all_eq_true.mpr fun k hk => (x k hk).1, ?_⟩, p⟩
        rw [beq_iff_eq]
        refine union_full (fun k hk => (stride_bit (x k hk).2.1 (x k hk).2.2).1) fun i hi j hj => ?_
        rcases w i hi j hj with h0 | ⟨k, hk, e1, e2⟩
        · simp at h0
        · exact ⟨k, hk, by rw [(stride_bit (x k hk).2.1 (x k hk).2.2).2 i j hj hi, e1, e2]; rfl⟩
      · rw [unionBits, ← Nat.or_assoc, ← cm]; exact q
  obtain ⟨p, q⟩ := key gs 0 ok
  unfold part
  rw [hb, hc, hd, Bool.and_eq_true, beq_iff_eq]
  exact ⟨p, by rw [← q, Nat.zero_or]⟩

/-- het volle masker van `b`, met het aantal rijen al geteld -/
theorem quick_full {b n z : ℕ} (h : (rows r b).length = n) (e : 2^n - 1 = z) : 2^(rows r b).length - 1 = z := by rw [h]; exact e

/-! ## De maskers zelf (`Memo.valid`) -/
/-- welke rijen lijn `twos[i]` bevatten: bit `N*i+j` voor rij `j` -/
noncomputable def rowOK (src : Layer) (N R : ℕ) : Bool :=
  mapF setOf src fun Ss => both (Nat.beq Ss.length N) (both (all (fun s => Nat.beq (Nat.land s twoSet) s) Ss)
    (Nat.beq (pk N (fun e => pk 1 (fun s => Nat.land (Nat.shiftRight s e) 1) Ss) twos) R))
structure Rijen (src : Layer) (N R : ℕ) : Prop where
  len : src.length = N
  sub : ∀ t ∈ src, ∀ m ∈ t, m ∈ twos
  bit : ∀ i e, twos[i]? = some e → ∀ j t, src[j]? = some t → (R.testBit (N*i+j) = true ↔ e ∈ t)
theorem pk1_lt (e : ℕ) : ∀ l : List ℕ, pk 1 (fun s => Nat.land (Nat.shiftRight s e) 1) l < 2^l.length
  | [] => Nat.two_pow_pos _
  | s :: l => by
    have := pk1_lt e l
    have : Nat.land (Nat.shiftRight s e) 1 ≤ 1 := Nat.and_le_right
    rw [pk_cons, List.length_cons, Nat.pow_succ]; omega
theorem rijen_ok {src : Layer} {N R : ℕ} (ok : rowOK src N R = true) : Rijen src N R := by
  simp only [rowOK, mapF_eq, both_iff, List.length_map] at ok
  obtain ⟨a, b, c⟩ := ok
  have a := eq_beq a
  have c := eq_beq c
  refine ⟨a, fun t ht m hm => ?_, fun i e he j t hj => ?_⟩
  · have z : setOf t &&& twoSet = setOf t := eq_beq (all_iff.mp b _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have on := (setOf_bit t m).mpr hm
    rw [← z, Nat.testBit_and, Bool.and_eq_true] at on
    exact (twoSet_bit m).mp on.2
  · have jN : j < N := by rw [← a]; exact (List.getElem?_eq_some_iff.mp hj).1
    have one (l : List ℕ) (e : ℕ) : ∀ s ∈ l, Nat.land (Nat.shiftRight s e) 1 < 2^1 := fun s _ => Nat.lt_succ_of_le Nat.and_le_right
    have small : ∀ e ∈ twos, pk 1 (fun s => Nat.land (Nat.shiftRight s e) 1) (src.map setOf) < 2^N := by
      intro e _
      have := pk1_lt e (src.map setOf)
      rwa [List.length_map, a] at this
    rw [← c, pk_testBit _ _ small i jN, he]
    change (pk 1 (fun s => Nat.land (Nat.shiftRight s e) 1) (src.map setOf)).testBit j = true ↔ _
    have g := pk_testBit (W := 1) (fun s => Nat.land (Nat.shiftRight s e) 1) (src.map setOf) (one _ e) j (b := 0) (by decide)
    rw [Nat.one_mul, Nat.add_zero, List.getElem?_map, hj] at g
    rw [g]
    change ((setOf t >>> e) &&& 1).testBit 0 = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero, ← setOf_bit t e]; simp

/-- loop alle 36 lijnen langs: `A` verzamelt rijen per kleur, `T` de rijen waarin een kleur twee keer voorkomt -/
noncomputable def verf (w N FN : ℕ) (es : List ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (fun _ _ A T k => k A T) (fun _ _ rc s R A T k =>
    force (Nat.mul N (Nat.mod (Nat.land (Nat.shiftRight w (Nat.mul 4 (Nat.land s 65535))) 15) 9)) fun sh =>
    force (Nat.shiftLeft (Nat.land R FN) sh) fun b => force (Nat.lor T (Nat.land A b)) fun T => force (Nat.lor A b) fun A =>
    force (Nat.shiftRight s 16) fun s => force (Nat.shiftRight R N) fun R => rc s R A T k) es

/-- toestand na de lijnen `P`: `A` en `T` per kleur `c` en rij `j` -/
def Staat (col' : ℕ → ℕ) (src : Layer) (N : ℕ) (P : List ℕ) (A T : ℕ) : Prop :=
  ∀ c j t, src[j]? = some t → (A.testBit (N*c+j) = true ↔ ∃ e ∈ P, col' e = c ∧ e ∈ t) ∧
    (T.testBit (N*c+j) = true ↔ ∃ e ∈ P, ∃ f ∈ P, e ≠ f ∧ col' e = c ∧ col' f = c ∧ e ∈ t ∧ f ∈ t)

theorem verf_ok {w code N R0 : ℕ} {src : Layer} {k : ℕ → ℕ → Bool} (H : Rijen src N R0) (nd : twos.Nodup) :
    ∀ (es P : List ℕ) (s R A T : ℕ), twos = P ++ es → (∀ m ∈ es, imgQ code m < 512) → s = spots es code → R = R0 >>> (N*P.length) →
    Staat (fun e => (col w (imgQ code e)).val) src N P A T → verf (cut 2100 w) N (2^N-1) es s R A T k = true →
    ∃ A T, Staat (fun e => (col w (imgQ code e)).val) src N twos A T ∧ k A T = true
  | [], P, s, R, A, T, e, _, _, _, st, h => by rw [List.append_nil] at e; exact ⟨A, T, by rw [e]; exact st, h⟩
  | a :: es, P, s, R, A, T, e, small, hs, hR, st, h => by
    have ha := small a (by simp)
    have low : Nat.land s 65535 = imgQ code a := by
      rw [hs]; change (pk 16 (fun m => imgQ code m) (a :: es)) &&& (2^16-1) = _
      rw [pk_cons, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hi : Nat.shiftRight s 16 = spots es code := by
      rw [hs]; change (pk 16 (fun m => imgQ code m) (a :: es)) >>> 16 = pk 16 _ es
      rw [pk_cons, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have cv : Nat.mod (Nat.land (Nat.shiftRight (cut 2100 w) (Nat.mul 4 (imgQ code a))) 15) 9 = (col w (imgQ code a)).val := by
      change (((w &&& (2^2100-1)) >>> (4*imgQ code a)) &&& 15) % 9 = ((w >>> (4*imgQ code a)) % 16) % 9
      congr 1
      rw [show (16:ℕ) = 2^4 from rfl, ← Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and,
        Nat.testBit_two_pow_sub_one, show (15:ℕ) = 2^4-1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 4
      · rw [decide_eq_true (show 4*imgQ code a+j < 2100 by omega), Bool.and_true]
      · simp [hj]
    change (force (Nat.mul N (Nat.mod (Nat.land (Nat.shiftRight (cut 2100 w) (Nat.mul 4 (Nat.land s 65535))) 15) 9)) fun sh =>
      force (Nat.shiftLeft (Nat.land R (2^N-1)) sh) fun b => force (Nat.lor T (Nat.land A b)) fun T => force (Nat.lor A b) fun A =>
      force (Nat.shiftRight s 16) fun s => force (Nat.shiftRight R N) fun R => verf (cut 2100 w) N (2^N-1) es s R A T k) = true at h
    rw [low, cv, hi] at h
    simp only [force_eq] at h
    refine verf_ok H nd es (P ++ [a]) _ _ _ _ (by rw [e]; simp) (fun m hm => small m (by simp [hm])) rfl ?_ ?_ h
    · rw [hR]
      change (R0 >>> (N*P.length)) >>> N = _
      rw [← Nat.shiftRight_add, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
    · intro c j t ht
      have jN : j < N := by rw [← H.len]; exact (List.getElem?_eq_some_iff.mp ht).1
      have at' : twos[P.length]? = some a := by rw [e, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have notin : a ∉ P := by
        rw [e] at nd; intro m
        exact (List.nodup_append.mp nd).2.2 a m a (by simp) rfl
      have bb : (Nat.shiftLeft (Nat.land R (2^N-1)) (Nat.mul N (col w (imgQ code a)).val)).testBit (N*c+j) = true ↔ (col w (imgQ code a)).val = c ∧ a ∈ t := by
        change ((R &&& (2^N-1)) <<< (N * (col w (imgQ code a)).val)).testBit (N*c+j) = true ↔ _
        generalize (col w (imgQ code a)).val = ca
        rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have : ca = c := by
            rcases Nat.lt_trichotomy ca c with lt | eq | gt
            · have := Nat.mul_le_mul_left N (show ca+1 ≤ c from lt); rw [Nat.mul_add, Nat.mul_one] at this; omega
            · exact eq
            · have := Nat.mul_le_mul_left N (show c+1 ≤ ca from gt); rw [Nat.mul_add, Nat.mul_one] at this; omega
          subst this
          rw [Nat.add_sub_cancel_left, hR, Nat.testBit_shiftRight] at h2
          exact ⟨rfl, (H.bit _ a at' j t ht).mp h2⟩
        · rintro ⟨rfl, h⟩
          rw [Nat.add_sub_cancel_left, hR, Nat.testBit_shiftRight]
          exact ⟨by omega, (H.bit _ a at' j t ht).mpr h, jN⟩
      obtain ⟨sA, sT⟩ := st c j t ht
      constructor
      · change (A ||| _).testBit _ = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, sA, bb]
        constructor
        · rintro (⟨f, m, p⟩ | p)
          · exact ⟨f, by simp [m], p⟩
          · exact ⟨a, by simp, p⟩
        · rintro ⟨f, m, p⟩
          rcases List.mem_append.mp m with m | m
          · exact .inl ⟨f, m, p⟩
          · rw [List.mem_singleton.mp m] at p; exact .inr p
      · change (T ||| (A &&& _)).testBit _ = true ↔ _
        rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, sA, sT, bb]
        constructor
        · rintro (⟨f, m, g, n, p⟩ | ⟨⟨f, m, p, q⟩, u, v⟩)
          · exact ⟨f, by simp [m], g, by simp [n], p⟩
          · exact ⟨f, by simp [m], a, by simp, fun x => notin (x ▸ m), p, u, q, v⟩
        · rintro ⟨f, m, g, n, ne, p, q, u, v⟩
          rcases List.mem_append.mp m with m1 | m1 <;> rcases List.mem_append.mp n with n1 | n1
          · exact .inl ⟨f, m1, g, n1, ne, p, q, u, v⟩
          · rw [List.mem_singleton.mp n1] at q v; exact .inr ⟨⟨f, m1, p, u⟩, q, v⟩
          · rw [List.mem_singleton.mp m1] at p u; exact .inr ⟨⟨g, n1, q, v⟩, p, u⟩
          · exact absurd ((List.mem_singleton.mp m1).trans (List.mem_singleton.mp n1).symm) ne

def negen : List ℕ := [0,1,2,3,4,5,6,7,8]
noncomputable def vakje (np nk PW SP N FN R k x : ℕ) : Bool :=
  both (Nat.ble (Nat.succ (Nat.div k nk)) np) (force (lane 2104 PW (Nat.div k nk)) fun e => force (Nat.shiftRight e 4) fun w =>
    force (lane 576 SP (Nat.mod k nk)) fun s => verf w N FN twos s R 0 0 fun A T =>
      Nat.beq (Nat.succ (Nat.xor FN (Nat.land FN (Nat.lor (orAll (fun c => Nat.shiftRight T (Nat.mul N c)) negen) (Nat.shiftRight A (Nat.mul N (Nat.land e 15))))))) x)
noncomputable def validQ (np nk PW SP N FN R : ℕ) (xs : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun x _ rc k => Bool.rec (both (vakje np nk PW SP N FN R k x) (rc (Nat.succ k))) (rc (Nat.succ k)) (Nat.beq x 0)) xs
structure Plekken (K : Slim.Kit r) (SP : ℕ) : Prop where
  eq : pk 576 (spots twos) K.backs = SP
  small : ∀ c ∈ K.backs, ∀ m ∈ twos, imgQ c m < 512
noncomputable def plekOK (backs : List ℕ) (SP : ℕ) : Bool := both (spotsOK twos backs) (Nat.beq (pk 576 (spots twos) backs) SP)
theorem plek_ok {SP : ℕ} (ok : plekOK K.backs SP = true) : Plekken K SP := by
  obtain ⟨a, b⟩ := both_iff.mp ok
  exact ⟨eq_beq b, fun c hc m hm => Nat.le_of_ble_eq_true (all_iff.mp (all_iff.mp (both_iff.mp a).2 c hc) m hm)⟩

theorem scatter_bit : ∀ (l : List Bool), scatter 1 l < 2^l.length ∧ ∀ j (h : j < l.length), (scatter 1 l).testBit j = l[j]
  | [] => ⟨Nat.one_pos, by simp⟩
  | b :: l => by
    obtain ⟨a, c⟩ := scatter_bit l
    have e : scatter 1 (b :: l) = 2^1 * scatter 1 l + (if b then 1 else 0) := by rw [scatter]; omega
    have sm : (if b then 1 else 0) < 2^1 := by cases b <;> decide
    refine ⟨?_, fun j h => ?_⟩
    · rw [e, List.length_cons, Nat.pow_succ]; omega
    · rw [e, Nat.testBit_two_pow_mul_add _ sm]
      cases j with
      | zero => cases b <;> simp
      | succ j => simp only [show ¬ j+1 < 1 by omega, ite_false, Nat.add_sub_cancel, List.getElem_cons_succ]; exact c j (by simpa using h)

theorem vakje_ok {n np nk PW SP N R k x : ℕ} {src : Layer} (V : Vast K np nk PW) (Pl : Plekken K SP) (hs : rows r n = src) (H : Rijen src N R)
    (ok : vakje np nk PW SP N (2^N-1) R k x = true) : K.bits n k + 1 = x := by
  obtain ⟨p, q⟩ := both_iff.mp ok
  have p : k / nk < np := Nat.le_of_ble_eq_true p
  rw [← V.nk, ← V.np] at p
  have pos := K.pos
  simp only [force_eq] at q
  let i := k / K.backs.length
  have hj : k % K.backs.length < K.backs.length := Nat.mod_lt _ pos
  let code := K.backs[k % K.backs.length]
  have wl : ∀ e ∈ K.palette, wordOf e < 2^2104 := by
    intro e _
    have h1 := cut_lt 2100 e.1
    have h2 := e.2.isLt
    change 16 * cut 2100 e.1 + e.2.val < 2^2104
    have e3 : (2:ℕ)^2104 = 16 * 2^2100 := by rw [show 2104 = 4 + 2100 from rfl, Nat.pow_add]
    rw [e3]; omega
  have w1 : lane 2104 PW (Nat.div k nk) = wordOf K.palette[i] := by rw [← V.nk, ← V.pw]; exact pk_get wordOf K.palette i p wl
  have s1 : lane 576 SP (Nat.mod k nk) = spots twos code := by
    rw [← V.nk, ← Pl.eq]
    exact pk_get (spots twos) K.backs _ hj fun c hc => spots_lt (Pl.small c hc)
  rw [w1, s1] at q
  have en : K.entry (K.index k) = K.palette[i] := by
    change K.palette[i]?.getD (0,0) = _
    rw [List.getElem?_eq_getElem p]; rfl
  have co : K.code k = code := rfl
  have e1 : Nat.shiftRight (wordOf K.palette[i]) 4 = cut 2100 K.palette[i].1 := by
    change (16 * cut 2100 K.palette[i].1 + K.palette[i].2.val) >>> 4 = _
    have := K.palette[i].2.isLt
    rw [Nat.shiftRight_eq_div_pow]; omega
  have e2 : Nat.land (wordOf K.palette[i]) 15 = K.palette[i].2.val := by
    change (16 * cut 2100 K.palette[i].1 + K.palette[i].2.val) &&& (2^4-1) = _
    have := K.palette[i].2.isLt
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [e1, e2] at q
  have sm := Pl.small code (List.getElem_mem hj)
  obtain ⟨A, T, st, fin⟩ := verf_ok H (by decide +kernel) twos [] _ _ 0 0 rfl sm rfl (by simp) (fun c j t _ => by simp) q
  have fin := eq_beq fin
  rw [← fin]
  change _ = ((2^N-1) ^^^ ((2^N-1) &&& (orAll (fun c => T >>> (N*c)) negen ||| (A >>> (N*K.palette[i].2.val))))) + 1
  congr 1
  have len := H.len
  have tw13 : ∀ m ∈ twos, m < 8192 := by decide +kernel
  obtain ⟨blt, bb⟩ := scatter_bit ((rows r n).map (K.quick k))
  change scatter 1 ((rows r n).map (K.quick k)) = _
  rw [hs] at blt bb ⊢
  rw [List.length_map, len] at blt
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hjN : j < N
  · have hj' : j < src.length := by rw [len]; exact hjN
    rw [bb j (by simpa using hj'), List.getElem_map, decide_eq_true hjN, Bool.true_and, Bool.true_xor]
    have ht := List.getElem?_eq_getElem hj'
    have pt (m : ℕ) (hm : m ∈ src[j]) : K.paint k m = col K.palette[i].1 (imgQ code m) := by
      rw [Slim.Kit.paint, en, co, imgQ_eq (tw13 m (H.sub _ (List.getElem_mem hj') m hm))]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, Nat.testBit_or, Bool.or_eq_true, orAll_bit, Nat.testBit_shiftRight, (st _ j _ ht).1]
    simp only [Nat.testBit_shiftRight, Slim.Kit.quick, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro h (⟨c, _, hc⟩ | ⟨e, _, hc, he⟩)
      · obtain ⟨e, _, f, _, ne, ce, cf, he, hf⟩ := (st c j _ ht).2.mp hc
        have := ((h e he).2 f hf).resolve_left ne
        rw [pt e he, pt f hf] at this
        exact this (Fin.ext (ce.trans cf.symm))
      · have := (h e he).1.2
        rw [pt e he, en] at this
        exact this (Fin.ext hc)
    · intro h m hm
      have mt := H.sub _ (List.getElem_mem hj') m hm
      refine ⟨⟨tw13 m mt, fun e => h (.inr ⟨m, mt, ?_, hm⟩)⟩, fun f hf => ?_⟩
      · rw [pt m hm, en] at e; exact congrArg Fin.val e
      · by_cases e : m = f
        · exact .inl e
        · right; intro cc
          rw [pt m hm, pt f hf] at cc
          refine h (.inl ⟨(col K.palette[i].1 (imgQ code m)).val, ?_, ?_⟩)
          · have := (col K.palette[i].1 (imgQ code m)).isLt
            simp only [negen, List.mem_cons, List.not_mem_nil, or_false]; omega
          · exact (st _ j _ ht).2.mpr ⟨m, mt, f, H.sub _ (List.getElem_mem hj') f hf, e, rfl, by rw [cc], hm, hf⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le blt (Nat.pow_le_pow_right (by decide) (by omega))), decide_eq_false hjN]; simp

theorem quick_valid {n np nk PW SP N R : ℕ} {src : Layer} (V : Vast K np nk PW) (Pl : Plekken K SP) (hs : rows r n = src) (H : Rijen src N R) :
    ∀ {xs : List ℕ} {i : ℕ}, validQ np nk PW SP N (2^N-1) R xs i = true → Memo.valid (K.bits n) i xs = true
  | [], _, _ => rfl
  | x :: xs, i, h => by
    change (Bool.rec (both (vakje np nk PW SP N (2^N-1) R i x) (validQ np nk PW SP N (2^N-1) R xs (Nat.succ i))) (validQ np nk PW SP N (2^N-1) R xs (Nat.succ i)) (Nat.beq x 0) : Bool) = true at h
    rw [Memo.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    cases z : Nat.beq x 0 with
    | true => rw [z] at h; exact ⟨.inl (eq_beq z), quick_valid V Pl hs H h⟩
    | false =>
      rw [z] at h
      obtain ⟨a, b⟩ := both_iff.mp h
      exact ⟨.inr (vakje_ok V Pl hs H a), quick_valid V Pl hs H b⟩

/-! ## Blokken met de leesplaatsen uit de tabel `SP` -/
/-- rangnummer van `m` in `twos`, of 36 -/
noncomputable def pos (m : ℕ) : List ℕ → ℕ → ℕ := List.rec (fun _ => 36) (fun e _ r i => Bool.rec (r (Nat.succ i)) i (Nat.beq e m))
theorem pos_ok (m : ℕ) : ∀ (l : List ℕ) (i : ℕ), i + l.length = 36 → pos m l i < 36 → ∃ j, pos m l i = i + j ∧ l[j]? = some m
  | [], i, _, h => absurd h (by simp [show pos m [] i = 36 from rfl])
  | e :: l, i, len, h => by
    change (Bool.rec (pos m l (Nat.succ i)) i (Nat.beq e m) : ℕ) < 36 at h
    change ∃ j, (Bool.rec (pos m l (Nat.succ i)) i (Nat.beq e m) : ℕ) = i + j ∧ _
    cases z : Nat.beq e m with
    | true => exact ⟨0, rfl, by rw [List.getElem?_cons_zero, eq_beq z]⟩
    | false =>
      rw [z] at h
      obtain ⟨j, a, b⟩ := pos_ok m l (i+1) (by rw [List.length_cons] at len; omega) h
      exact ⟨j+1, a.trans (by omega), by rw [List.getElem?_cons_succ]; exact b⟩

noncomputable def plek (SP : ℕ) (is : List ℕ) (j : ℕ) : ℕ := force (lane 576 SP j) fun s => pk 16 (fun i => Nat.land (Nat.shiftRight s (Nat.mul 16 i)) 65535) is
theorem plek_eq {SP : ℕ} (Pl : Plekken K SP) {t : Rep} (sub : ∀ m ∈ t, pos m twos 0 < 36) {j : ℕ} (hj : j < K.backs.length) :
    plek SP (t.map fun m => pos m twos 0) j = spots t K.backs[j] := by
  have wide : ∀ c ∈ K.backs, spots twos c < 2^576 := fun c hc => spots_lt (Pl.small c hc)
  have sj : lane 576 SP j = spots twos K.backs[j] := by rw [← Pl.eq]; exact pk_get (spots twos) K.backs j hj wide
  rw [plek, force_eq, sj, spots, pk_map]
  refine pk_congr fun m hm => ?_
  obtain ⟨i, e, g⟩ := pos_ok m twos 0 rfl (sub m hm)
  rw [Nat.zero_add] at e
  have hi : i < twos.length := (List.getElem?_eq_some_iff.mp g).1
  have v : twos[i] = m := by rw [List.getElem?_eq_getElem hi] at g; exact Option.some.inj g
  rw [e]
  have := pk_get (W := 16) (fun m => imgQ K.backs[j] m) twos i hi fun m hm => by
    have := Pl.small _ (List.getElem_mem hj) m hm; omega
  rw [v] at this; exact this

noncomputable def fastPart3 (np nk PW SP nb nc nd Tb Tc Td : ℕ) (t : Rep) (gs : List (List ℕ)) (z : ℕ) : Bool :=
  both (Nat.ble nd nc) (mapF (fun m => pos m twos 0) t fun is => both (all (fun i => Nat.ble (Nat.succ i) 36) is)
    (force (pk (Nat.mul 16 t.length) (plek SP is) (List.range nk)) fun Sh =>
      force (pk nc (fun _ => 1) (List.range nd)) fun M => force (pk (Nat.succ nc) (fun _ => 1) (List.range nd)) fun O =>
      force (Nat.mul O (Nat.sub (Nat.pow 2 nc) 1)) fun Full =>
      groupsQ (flagQ t np nk Sh PW) nb nc nd Tb Tc Td M O Full z gs 0))

theorem pk_range {X : Type} {W : ℕ} (f : X → ℕ) (g : ℕ → ℕ) (l : List X) (h : ∀ j (hj : j < l.length), g j = f l[j]) :
    pk W g (List.range l.length) = pk W f l := by
  have e : (List.range l.length).map g = l.map f := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.length_map] at h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range]; exact h j h2
  calc pk W g (List.range l.length) = pk W id ((List.range l.length).map g) := (pk_map id g _).symm
    _ = pk W id (l.map f) := by rw [e]
    _ = pk W f l := pk_map id f l

theorem quick_part3 {b c d nb nc nd np nk PW SP Tb Tc Td : ℕ} {t : Rep} {gs : List (List ℕ)} {z : ℕ} (V : Vast K np nk PW) (Pl : Plekken K SP)
    (hb : (rows r b).length = nb) (hc : (rows r c).length = nc) (hd : (rows r d).length = nd)
    (lb : Tafel K data b nb Tb) (lc : Tafel K data c nc Tc) (ld : Tafel K data d nd Td)
    (ok : fastPart3 np nk PW SP nb nc nd Tb Tc Td t gs z = true) : part K data b c d t gs z = true := by
  simp only [fastPart3, both_iff, force_eq, mapF_eq] at ok
  obtain ⟨le, sub, ok⟩ := ok
  have sub m (hm : m ∈ t) : pos m twos 0 < 36 := Nat.le_of_ble_eq_true (all_iff.mp sub _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have tw m (hm : m ∈ t) : m ∈ twos := by
    obtain ⟨j, _, g⟩ := pos_ok m twos 0 rfl (sub m hm); exact List.mem_of_getElem? g
  have e : pk (Nat.mul 16 t.length) (plek SP (t.map fun m => pos m twos 0)) (List.range nk) = pk (16*t.length) (spots t) K.backs := by
    rw [← V.nk]; exact pk_range (spots t) _ K.backs fun j hj => plek_eq Pl sub hj
  rw [e] at ok
  refine groups_ok hb hc hd (Nat.le_of_ble_eq_true le) (fun k hk => flag_ok' K ?_ ?_ ?_) lb lc ld ok
  · exact fun m hm => (show ∀ m ∈ twos, m < 8192 by decide +kernel) m (tw m hm)
  · exact fun c hc m hm => Pl.small c hc m (tw m hm)
  · rw [V.np, V.nk, V.pw]; exact hk
end EFL13M33Three.QuadNine.OddFour.Tables
