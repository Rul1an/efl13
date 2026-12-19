module
public import EFL13.M33Three.TriangleOrdered
public import EFL13.Quick.LaneWide
/-!
# Alle driehoeken van een rij in stroken

Voor vaste `i` en `j` worden alle `k` tegelijk getoetst: elk veld van de matrix is een strook.
-/
@[expose] public section
namespace EFL13M33Three.Triangle.Packed
open EFLQuick EFLQuick.Wide
namespace Quick

/-- bovenste bit van elke strook die niet nul is -/
noncomputable def live (h l v : Nat) : Nat := Nat.land (Nat.lor (Nat.add (Nat.land v l) l) v) h
/-- veldwaarde min een; nul blijft nul -/
noncomputable def less (s o nz v : Nat) : Nat := Nat.sub v (Nat.land (Nat.shiftRight nz s) o)
noncomputable def pair (h l na da nb db t : Nat) : Bool :=
  Nat.beq (Nat.lor (live h l (Nat.land (Nat.land t da) db)) (Nat.xor h (Nat.land na nb))) h
noncomputable def one (s o h l na da v R : Nat) : Bool :=
  Bool.rec (pair h l na da (live h l R) (less s o (live h l R) R) (Nat.mul o (Nat.sub v 1))) true (Nat.beq v 0)
noncomputable def rowsGo (w s o h l f na da n : Nat) : List Nat → Nat → Bool :=
  Nat.rec (fun _ _ => true) (fun _ r rs a => List.rec false (fun R rs' _ => Bool.rec false (r rs' (Nat.shiftRight a w))
      (one s o h l na da (Nat.land a (Nat.sub (Nat.pow 2 w) 1)) (Nat.land R f))) rs) n
noncomputable def skip (n : Nat) : List Nat → List Nat :=
  Nat.rec (fun l => l) (fun _ r l => List.rec [] (fun _ t _ => r t) l) n
noncomputable def rowGo (w s o n i A : Nat) (rs : List Nat) : Bool :=
  rowsGo w s o (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) (Nat.mul o (Nat.sub (Nat.pow 2 w) 1))
    (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) (Nat.land A (Nat.mul o (Nat.sub (Nat.pow 2 w) 1))))
    (less s o (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) (Nat.land A (Nat.mul o (Nat.sub (Nat.pow 2 w) 1))))
      (Nat.land A (Nat.mul o (Nat.sub (Nat.pow 2 w) 1))))
    (Nat.sub n i) (skip i rs) (Nat.shiftRight A (Nat.mul w i))

theorem skip_eq : ∀ n l, skip n l = l.drop n
  | 0, _ => rfl
  | n+1, [] => by simp [skip]
  | n+1, _ :: l => (skip_eq n l).trans (by simp)

theorem one_field {s v : Nat} (hv : v < 2^(s+1)) :
    ((((v &&& (2^s-1)) + (2^s-1)) ||| v) &&& 2^s) = if v = 0 then 0 else 2^s := by
  have p := Nat.two_pow_pos s
  have pick (x : Nat) (b : Bool) (h : x.testBit s = b) : x &&& 2^s = if b = true then 2^s else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases e : s = j
    · subst e; rw [h]; cases b <;> simp
    · cases b <;> simp [e, Nat.testBit_two_pow]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  by_cases z : v = 0
  · subst z
    rw [ite_eq_left rfl, pick _ false]
    · rfl
    · simp [Nat.testBit_two_pow_sub_one]
  · rw [ite_eq_right z, pick _ true]
    · rfl
    · rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases big : 2^s ≤ v
      · right
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (k := 1) (by omega) (by rw [Nat.pow_succ] at hv; omega)]; rfl
      · left
        rw [Nat.mod_eq_of_lt (by omega), Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; rfl

section
variable {s n o : Nat} (ho : Is (s+1) (List.range' 0 n) o (fun _ => 1))
include ho
theorem live_is {v : Nat} {f : Nat → Nat} (hv : Is (s+1) (List.range' 0 n) v f) :
    Is (s+1) (List.range' 0 n) (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) v)
      (fun k => if f k = 0 then 0 else 2^s) := by
  have p := Nat.two_pow_pos s
  have q : 2^(s+1) = 2 * 2^s := by rw [Nat.pow_succ]; ring
  have hh := ho.const (2^s) (by omega)
  have hl := ho.const (2^s-1) (by omega)
  have r := (((hv.land hl).add hl (fun x _ => by
    have : f x &&& (2^s-1) ≤ 2^s-1 := Nat.and_le_right
    omega)).lor hv).land hh
  refine ⟨r.1.trans ?_, fun x _ => by
    change (if f x = 0 then 0 else 2^s) < 2^(s+1)
    split <;> omega⟩
  have e : ∀ l : List Nat, (∀ x ∈ l, f x < 2^(s+1)) → pk (s+1) (fun x => (((f x &&& (2^s-1)) + (2^s-1)) ||| f x) &&& 2^s) l =
      pk (s+1) (fun k => if f k = 0 then 0 else 2^s) l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      rw [pk_cons, pk_cons, ih fun y hy => h y (by simp [hy]), one_field (h x (by simp))]
  exact e _ hv.2
theorem less_is {v nz : Nat} {f : Nat → Nat} (hv : Is (s+1) (List.range' 0 n) v f)
    (hz : Is (s+1) (List.range' 0 n) nz (fun k => if f k = 0 then 0 else 2^s)) :
    Is (s+1) (List.range' 0 n) (less s o nz v) (fun k => f k - ((if f k = 0 then 0 else 2^s) >>> s &&& 1)) := by
  refine hv.sub (hz.field s 1 (by omega) (by rw [Nat.add_sub_cancel_left]; decide) ho) fun k _ => ?_
  by_cases z : f k = 0
  · simp [z]
  · rw [ite_eq_right z]
    have : (2^s >>> s) &&& 1 ≤ 1 := Nat.and_le_right
    omega
end

def field (v : Nat) : Option Nat := if v = 0 then none else some (v-1)

theorem pair_ok {s n o A R v : Nat} {a b : Nat → Nat} (ho : Is (s+1) (List.range' 0 n) o (fun _ => 1))
    (hA : Is (s+1) (List.range' 0 n) A a) (hR : Is (s+1) (List.range' 0 n) R b) (hv : v < 2^(s+1))
    (h : one s o (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1))
      (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) A)
      (less s o (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) A) A) v R = true) :
    ∀ k < n, triangleOK (field v) (field (a k)) (field (b k)) = true := by
  intro k hk
  have km : k ∈ List.range' 0 n := by simpa using hk
  by_cases z : v = 0
  · simp [field, z, triangleOK]
  have p := Nat.two_pow_pos s
  have q : 2^(s+1) = 2 * 2^s := by rw [Nat.pow_succ]; ring
  have h : pair (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) A) (less s o (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) A) A)
      (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) R) (less s o (live (Nat.mul o (Nat.pow 2 s)) (Nat.mul o (Nat.sub (Nat.pow 2 s) 1)) R) R) (Nat.mul o (Nat.sub v 1)) = true := by
    rcases or_rec h with t | t
    · exact absurd (Nat.eq_of_beq_eq_true t) z
    · exact t
  have nA := live_is ho hA
  have nR := live_is ho hR
  have hh := ho.const (2^s) (by omega)
  have t := (live_is ho (((ho.const (v-1) (by omega)).land (less_is ho hA nA)).land (less_is ho hR nR))).lor (hh.xor (nA.land nR))
  have e := t.eq hh (Nat.eq_of_beq_eq_true h) k km
  by_cases za : a k = 0
  · simp [field, za, triangleOK, z]
  by_cases zb : b k = 0
  · simp [field, zb, za, triangleOK, z]
  have one : (2^s >>> s) &&& 1 = 1 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_self p]; rfl
  simp only [za, zb, ite_false, one, Nat.and_self, Nat.xor_self, Nat.or_zero] at e
  have ne : (v-1) &&& (a k - 1) &&& (b k - 1) ≠ 0 := by
    intro y
    rw [ite_eq_left y] at e
    omega
  simpa [field, z, za, zb, triangleOK] using ne

theorem rowsGo_ok {w s o h l f na da : Nat} (n : Nat) : ∀ rs a, rowsGo w s o h l f na da n rs a = true →
    ∀ d < n, ∃ R, rs[d]? = some R ∧ one s o h l na da ((a >>> (w*d)) &&& (2^w-1)) (Nat.land R f) = true := by
  induction n with
  | zero => intro _ _ _ d hd; omega
  | succ n ih =>
    intro rs a ok d hd
    cases rs with
    | nil => cases ok
    | cons R rs =>
      obtain ⟨p, q⟩ := and_rec ok
      cases d with
      | zero => exact ⟨R, by simp, by simpa using p⟩
      | succ d =>
        obtain ⟨R', e, t⟩ := ih rs (a >>> w) q d (by omega)
        refine ⟨R', by simpa using e, ?_⟩
        rw [← Nat.shiftRight_add, show w + w*d = w*(d+1) by ring] at t
        exact t
end Quick

noncomputable def quickTriangles (n : Nat) (m : Matrix) (i : Nat) : Bool :=
  Bool.rec false (Quick.rowGo m.width (Nat.sub m.width 1) (pk m.width (fun _ => 1) (List.range' 0 n)) n i m.rows[i]! m.rows.toList)
    (Nat.ble 1 m.width)

/-- Wie de strokentoets doorstaat, doorstaat de toets per driehoek. -/
theorem ordered_of_quick {n : Nat} {m : Matrix} {i : Nat} (h : quickTriangles n m i = true) : orderedTriangles n m i = true := by
  obtain ⟨w1, h⟩ := and_rec h
  obtain ⟨s, hs⟩ : ∃ s, m.width = s+1 := ⟨m.width-1, by have := Nat.le_of_ble_eq_true w1; omega⟩
  rw [hs] at h
  have ho : Is (s+1) (List.range' 0 n) (pk (s+1) (fun _ => 1) (List.range' 0 n)) (fun _ => 1) :=
    ⟨rfl, fun _ _ => Nat.one_lt_two_pow (by omega)⟩
  have p := Nat.two_pow_pos (s+1)
  have hf := ho.const (2^(s+1)-1) (by omega)
  have F (R : Nat) := fields_is (2^(s+1)-1) (by omega) R n hf
  have go := Quick.rowsGo_ok (n-i) _ _ h
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  have hj := List.mem_range'_1.mp hj
  have hk := List.mem_range'_1.mp hk
  obtain ⟨R, e, t⟩ := go (j-i) (by omega)
  rw [Quick.skip_eq, List.getElem?_drop, show i+(j-i) = j by omega] at e
  have eR : m.rows[j]! = R := by
    rw [getElem!_def, ← Array.getElem?_toList, e]
  have sh : m.rows[i]! >>> ((s+1)*i) >>> ((s+1)*(j-i)) = m.rows[i]! >>> ((s+1)*j) := by
    rw [← Nat.shiftRight_add, ← Nat.mul_add, show i+(j-i) = j by omega]
  have t := Quick.pair_ok ho (F _) (F _) (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)) t k (by omega)
  have t : triangleOK (Quick.field ((m.rows[i]! >>> ((s+1)*i) >>> ((s+1)*(j-i))) &&& (2^(s+1)-1)))
    (Quick.field ((m.rows[i]! >>> ((s+1)*k)) &&& (2^(s+1)-1))) (Quick.field ((R >>> ((s+1)*k)) &&& (2^(s+1)-1))) = true := t
  rw [sh, ← eR] at t
  simp only [entry, hs]
  exact t
end EFL13M33Three.Triangle.Packed
