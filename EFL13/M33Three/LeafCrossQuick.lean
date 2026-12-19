module
public import EFL13.M33Three.LeafCrossRect
public import EFL13.LaneWords
/-!
# Rijen en kleuringen tegelijk controleren

`rect`, `matrix` en de rijentabel `trays` vragen of elk paar rijen een gemeenschappelijke kleuring heeft.
Hier staan alle rijen naast elkaar in stroken van een getal. `rect_quick`, `rect_part`, `matrix_quick` en
`tags_quick` bewijzen dat de snelle toets de bestaande uitspraak geeft.
-/
@[expose] public section
/-! Deel 1: rijen van onderling losse lijnen als bitcodes over de lijst `E`. -/
namespace EFL13M33Three.Cross.Quick
section
open EFLLanes Grid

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

variable (E : List Nat)
/-- de lijnen waarvan de bit aan staat -/
def pick (b : Nat) : List Nat := (bits E.length b).map (E.getD · 0)
/-- latere lijnen die los liggen van lijn `j` -/
noncomputable def nb (j : Nat) : Nat :=
  orL (fun i => Bool.rec 0 (Bool.rec 0 (Nat.pow 2 i) (Nat.beq (Nat.land (E.getD j 0) (E.getD i 0)) 0)) (Nat.blt j i)) (List.range E.length)

theorem orL_bit {Y : Type} (f : Y → Nat) (ys : List Y) (j : Nat) :
    (orL f ys).testBit j = true ↔ ∃ y ∈ ys, (f y).testBit j = true := by
  induction ys with
  | nil => simp [show orL f [] = 0 from rfl]
  | cons y ys ih =>
    change (f y ||| orL f ys).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp
theorem orL_lt {Y : Type} {n : Nat} {f : Y → Nat} (ys : List Y) (h : ∀ y ∈ ys, f y < 2^n) : orL f ys < 2^n := by
  induction ys with
  | nil => exact Nat.two_pow_pos n
  | cons y ys ih => exact Nat.or_lt_two_pow (h y (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem nb_bit (j i : Nat) : (nb E j).testBit i = true ↔ i < E.length ∧ j < i ∧ E.getD j 0 &&& E.getD i 0 = 0 := by
  rw [nb, orL_bit]
  constructor
  · rintro ⟨y, hy, h⟩
    have hy := List.mem_range.mp hy
    cases a : Nat.blt j y with
    | false => rw [a] at h; simp at h
    | true =>
      cases b : Nat.beq (Nat.land (E.getD j 0) (E.getD y 0)) 0 with
      | false => rw [a, b] at h; simp at h
      | true =>
        rw [a, b] at h
        have : y = i := by simpa [Nat.testBit_two_pow] using h
        subst this
        exact ⟨hy, by simpa [Nat.blt_eq] using a, Nat.eq_of_beq_eq_true b⟩
  · rintro ⟨hi, hj, z⟩
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    have a : Nat.blt j i = true := by simpa [Nat.blt_eq] using hj
    have b : Nat.beq (Nat.land (E.getD j 0) (E.getD i 0)) 0 = true := by
      change Nat.beq (E.getD j 0 &&& E.getD i 0) 0 = true; rw [z]; rfl
    rw [a, b]
    change (2^i).testBit i = true
    exact Nat.testBit_two_pow_self
theorem nb_lt (j : Nat) : nb E j < 2^E.length := by
  refine orL_lt _ fun i hi => ?_
  cases Nat.blt j i with
  | false => exact Nat.two_pow_pos _
  | true =>
    cases Nat.beq (Nat.land (E.getD j 0) (E.getD i 0)) 0 with
    | false => exact Nat.two_pow_pos _
    | true => exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi)

/-- uitlezen van strook `j` -/
theorem pk_at {X : Type} {W : Nat} {f : X → Nat} : ∀ {l : List X} {j : Nat} (hj : j < l.length), (∀ x ∈ l, f x < 2^W) →
    Nat.land (Nat.shiftRight (pk W f l) (W*j)) (2^W-1) = f l[j]
  | x :: l, 0, _, h => by
    change ((pk W f (x :: l)) >>> (W*0)) &&& (2^W-1) = f x
    rw [pk_cons, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (h x (by simp))]
  | x :: l, j+1, hj, h => by
    have ih := pk_at (W := W) (f := f) (l := l) (j := j) (by simpa using hj) (fun y hy => h y (by simp [hy]))
    change ((pk W f (x :: l)) >>> (W*(j+1))) &&& (2^W-1) = f (l[j]'(by simpa using hj))
    rw [← ih, pk_cons, show W*(j+1) = W + W*j by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm], Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (2^W*_+_) W, Nat.mul_add_div (Nat.two_pow_pos W), Nat.div_eq_of_lt (h x (by simp)), Nat.add_zero]
    rfl

noncomputable def sc (k : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => [0]) (fun _ r A => (bits E.length A).flatMap fun j => (r (A &&& nb E j)).map (2^j ||| ·)) k
noncomputable def gr (T m : Nat) (k : Nat) : Nat → Nat → List Nat → List Nat :=
  Nat.rec (fun _ p t => p :: t) (fun _ r A p t => force A fun A => loop (fun j t =>
    r (Nat.land A (Nat.land (Nat.shiftRight T (Nat.mul m j)) (Nat.sub (Nat.pow 2 m) 1))) (Nat.lor p (Nat.pow 2 j)) t) m A t) k

theorem flat_congr {X Y : Type} {f g : X → List Y} : ∀ {l : List X}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), flat_congr fun y hy => h y (by simp [hy])]
theorem foldr_flat {g : Nat → List Nat → List Nat} {h : Nat → List Nat} : ∀ (l : List Nat) (t : List Nat),
    (∀ j ∈ l, ∀ t, g j t = h j ++ t) → l.foldr g t = l.flatMap h ++ t
  | [], _, _ => rfl
  | j :: l, t, e => by
    rw [List.foldr_cons, foldr_flat l t (fun i hi => e i (by simp [hi])), e j (by simp), List.flatMap_cons, List.append_assoc]

theorem gr_eq : ∀ k A p t, A < 2^E.length →
    gr (pk E.length (nb E) (List.range E.length)) E.length k A p t = (sc E k A).map (p ||| ·) ++ t := by
  intro k
  induction k with
  | zero => intro A p t _; change p :: t = [p ||| 0] ++ t; rw [Nat.or_zero]; rfl
  | succ k ih =>
    intro A p t hA
    change (force A fun A => loop (fun j t => gr _ _ k (Nat.land A (Nat.land (Nat.shiftRight _ (Nat.mul E.length j)) (Nat.sub (Nat.pow 2 E.length) 1))) (Nat.lor p (Nat.pow 2 j)) t) E.length A t) = _
    rw [force_eq, loop_eq _ _ _ _ hA, foldr_flat (h := fun j => ((sc E k (A &&& nb E j)).map (2^j ||| ·)).map (p ||| ·))]
    · change _ = ((bits E.length A).flatMap fun j => (sc E k (A &&& nb E j)).map (2^j ||| ·)).map (p ||| ·) ++ t
      rw [List.map_flatMap]
    · intro j hj t
      have hj : j < E.length := List.mem_range.mp (List.mem_filter.mp hj).1
      have e := pk_at (W := E.length) (f := nb E) (l := List.range E.length) (j := j) (by simpa using hj) (fun x _ => nb_lt E x)
      rw [List.getElem_range] at e
      change gr _ _ k (Nat.land A (Nat.land (Nat.shiftRight _ (Nat.mul E.length j)) (Nat.sub (Nat.pow 2 E.length) 1))) _ t = _
      rw [show Nat.land (Nat.shiftRight (pk E.length (nb E) (List.range E.length)) (Nat.mul E.length j)) (Nat.sub (Nat.pow 2 E.length) 1) = nb E j from e,
        show Nat.land A (nb E j) = A &&& nb E j from rfl, ih _ _ _ (Nat.lt_of_le_of_lt (Nat.and_le_left : A &&& nb E j ≤ A) hA), List.map_map]
      congr 1
      exact List.map_congr_left fun b _ => by
        change (p ||| 2^j) ||| b = p ||| (2^j ||| b); rw [Nat.or_assoc]

theorem bits_from {A i n : Nat} (low : ∀ j, j < i → A.testBit j = false) : bits (i+n) A = (List.range' i n).filter A.testBit := by
  rw [bits, List.range_eq_range', ← List.range'_append_1, List.filter_append, List.filter_eq_nil_iff.mpr]
  · simp
  · intro j hj; simp at hj; simp [low j hj]

theorem pick_cons {i b : Nat} (hi : i < E.length) (low : ∀ j, j ≤ i → b.testBit j = false) :
    pick E (2^i ||| b) = E.getD i 0 :: pick E b := by
  obtain ⟨n, hn⟩ : ∃ n, E.length = i + (n+1) := ⟨E.length - i - 1, by omega⟩
  have a : bits E.length (2^i ||| b) = i :: bits E.length b := by
    rw [hn, bits_from (i := i) (n := n+1) (A := 2^i ||| b), bits_from (i := i) (n := n+1) (A := b), List.range'_succ]
    · rw [List.filter_cons, List.filter_cons, low i (le_refl _)]
      simp only [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
      congr 1
      exact List.filter_congr fun j hj => by
        simp at hj
        rw [Nat.testBit_or, Nat.testBit_two_pow]; simp; omega
    · intro j hj; exact low j (by omega)
    · intro j hj; rw [Nat.testBit_or, Nat.testBit_two_pow, low j (by omega)]; simp; omega
  rw [pick, a]; rfl

theorem select_eq : ∀ k n i u A, E.length = i + n → (∀ j, A.testBit j = true ↔ j < E.length ∧ i ≤ j ∧ u &&& E.getD j 0 = 0) →
    select k u (E.drop i) = (sc E k A).map (pick E) ∧ ∀ b ∈ sc E k A, ∀ j, j < i → b.testBit j = false := by
  intro k
  induction k with
  | zero =>
    intro n i u A _ _
    have p0 : pick E 0 = [] := by rw [pick, bits_up (h := 0) (by decide) _ (by omega)]; rfl
    refine ⟨?_, ?_⟩
    · change _ = [pick E 0]
      rw [p0]; cases E.drop i <;> rfl
    · intro b hb j _; obtain rfl : b = 0 := List.mem_singleton.mp hb; simp
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      intro i u A hn hA
      have z : bits E.length A = [] := by
        rw [bits, List.filter_eq_nil_iff]
        intro j hj; have := List.mem_range.mp hj
        intro h; have := (hA j).mp h; omega
      have : sc E (k+1) A = [] := by change (bits E.length A).flatMap _ = []; rw [z]; rfl
      rw [this, List.drop_eq_nil_of_le (by omega)]
      exact ⟨rfl, by simp⟩
    | succ n ihn =>
      intro i u A hn hA
      have hi : i < E.length := by omega
      let a := E.getD i 0
      have dr : E.drop i = a :: E.drop (i+1) := by
        rw [List.drop_eq_getElem_cons hi]; congr 1; simp [a, List.getD_eq_getElem?_getD, hi]
      -- de rest
      let A' := orL (fun j => if i+1 ≤ j ∧ u &&& E.getD j 0 = 0 then 2^j else 0) (List.range E.length)
      have hA' : ∀ j, A'.testBit j = true ↔ j < E.length ∧ i+1 ≤ j ∧ u &&& E.getD j 0 = 0 := by
        intro j
        rw [orL_bit]
        constructor
        · rintro ⟨y, hy, h⟩
          split at h
          · rename_i c
            have : y = j := by simpa [Nat.testBit_two_pow] using h
            subst this; exact ⟨List.mem_range.mp hy, c⟩
          · simp at h
        · rintro ⟨h, c⟩
          exact ⟨j, List.mem_range.mpr h, by simp only [c, and_self, ite_true]; exact Nat.testBit_two_pow_self⟩
      obtain ⟨t1, t2⟩ := ihn (i+1) u A' (by omega) hA'
      have lowA : ∀ j, j < i → A.testBit j = false := by
        intro j hj; by_contra h; have := (hA j).mp (by simpa using h); omega
      have lowA' : ∀ j, j < i → A'.testBit j = false := by
        intro j hj; by_contra h; have := (hA' j).mp (by simpa using h); omega
      have atA' : A'.testBit i = false := by
        by_contra h; have := (hA' i).mp (by simpa using h); omega
      have above : ∀ j, i < j → A.testBit j = A'.testBit j := by
        intro j hj
        rw [Bool.eq_iff_iff, hA, hA']
        constructor
        · rintro ⟨x, _, y⟩; exact ⟨x, hj, y⟩
        · rintro ⟨x, _, y⟩; exact ⟨x, by omega, y⟩
      have tail : ((List.range' (i+1) n).filter A.testBit) = bits E.length A' := by
        rw [hn, show i + (n+1) = (i+1) + n by omega, bits_from (i := i+1) (n := n) (A := A')]
        · exact List.filter_congr fun j hj => above j (by simp at hj; omega)
        · intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact lowA' j h
          · exact atA'
      have nbs : ∀ j, j ∈ bits E.length A' → A &&& nb E j = A' &&& nb E j := by
        intro j hj
        have hj := (hA' j).mp (List.mem_filter.mp hj).2
        apply Nat.eq_of_testBit_eq; intro l
        rw [Nat.testBit_and, Nat.testBit_and]
        cases c : (nb E j).testBit l with
        | false => simp
        | true => have := (nb_bit E j l).mp c; rw [above l (by omega)]
      have rest : (bits E.length A').flatMap (fun j => (sc E k (A &&& nb E j)).map (2^j ||| ·)) = sc E (k+1) A' := by
        change _ = (bits E.length A').flatMap (fun j => (sc E k (A' &&& nb E j)).map (2^j ||| ·))
        exact flat_congr fun j hj => by rw [nbs j hj]
      have whole : sc E (k+1) A = (if A.testBit i = true then (sc E k (A &&& nb E i)).map (2^i ||| ·) else []) ++ sc E (k+1) A' := by
        change (bits E.length A).flatMap (fun j => (sc E k (A &&& nb E j)).map (2^j ||| ·)) = _
        have : bits E.length A = (if A.testBit i = true then [i] else []) ++ bits E.length A' := by
          rw [← tail, hn, bits_from lowA, List.range'_succ, List.filter_cons]; split <;> rfl
        rw [this, List.flatMap_append, rest]; split <;> simp
      rw [whole, dr, select]
      by_cases c : u &&& a = 0
      · have bi : A.testBit i = true := (hA i).mpr ⟨hi, le_refl _, c⟩
        obtain ⟨s1, s2⟩ := ihk n (i+1) (u ||| a) (A &&& nb E i) (by omega) (by
          intro j
          rw [Nat.testBit_and, Bool.and_eq_true, hA, nb_bit, Nat.and_or_distrib_right]
          have : (u &&& E.getD j 0 ||| a &&& E.getD j 0) = 0 ↔ u &&& E.getD j 0 = 0 ∧ a &&& E.getD j 0 = 0 := Nat.or_eq_zero_iff
          rw [this]
          constructor
          · rintro ⟨⟨x, _, y⟩, _, z, w⟩; exact ⟨x, z, y, w⟩
          · rintro ⟨x, z, y, w⟩; exact ⟨⟨x, by omega, y⟩, x, z, w⟩)
        simp only [bi, ite_true, c, beq_self_eq_true]
        refine ⟨?_, ?_⟩
        · rw [List.map_append, ← t1, List.map_map, s1, List.map_map]
          congr 1
          exact List.map_congr_left fun b hb => (pick_cons E hi fun j hj => s2 b hb j (by omega)).symm
        · intro b hb j hj
          rcases List.mem_append.mp hb with hb | hb
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
            rw [Nat.testBit_or, Nat.testBit_two_pow, s2 b' hb' j (by omega)]; simp; omega
          · exact t2 b hb j (by omega)
      · have bi : A.testBit i = false := by
          by_contra h; exact c ((hA i).mp (by simpa using h)).2.2
        have c' : (u &&& a == 0) = false := by simpa using c
        simp only [bi, c', Bool.false_eq_true, ite_false, List.nil_append]
        exact ⟨t1, fun b hb j hj => t2 b hb j (by omega)⟩

/-- alle rijen van `k` losse lijnen, als codes -/
noncomputable def codes {α : Type} (k : Nat) (K : List Nat → α) : α :=
  force E.length fun m => whole m (nb E) 6 (List.range m) fun T => K (gr T m k (Nat.sub (Nat.pow 2 m) 1) 0 [])
noncomputable def cl (k : Nat) : List Nat := sc E k (2^E.length-1)

theorem codes_eq {α : Type} (k : Nat) (K : List Nat → α) : codes E k K = K (cl E k) := by
  rw [codes, force_eq, whole_eq]
  change K (gr (pk E.length (nb E) (List.range E.length)) E.length k (2^E.length-1) 0 []) = _
  rw [gr_eq E k _ 0 [] (Nat.sub_lt (Nat.two_pow_pos _) (by decide))]
  simp [cl]
theorem select_cl (k : Nat) : select k 0 E = (cl E k).map (pick E) := by
  have := (select_eq E k E.length 0 0 (2^E.length-1) (by omega) (by
    intro j; rw [Nat.testBit_two_pow_sub_one]; simp)).1
  rw [List.drop_zero] at this; exact this
end
end EFL13M33Three.Cross.Quick

/-! Deel 2: de kleurmaskers van alle rijen tegelijk, in stroken van `W` bits. -/
namespace EFL13M33Three.Cross.Quick
section
open EFLLanes Grid

structure It where
  v : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- kleuringen binnen `F` waarin twee onderdelen dezelfde kleur hebben -/
noncomputable def bad (F : Nat) (x y : It) : Nat :=
  Nat.xor F (Nat.land F (Nat.lor (Nat.lor (Nat.xor x.a y.a) (Nat.xor x.b y.b)) (Nat.lor (Nat.xor x.c y.c) (Nat.xor x.d y.d))))
noncomputable def vio (F : Nat) (l : List It) : Nat :=
  List.rec 0 (fun x xs r => Nat.lor r (orL (fun y => Nat.mul (Nat.land x.v y.v) (bad F x y)) xs)) l

theorem bad_bit (F : Nat) (x y : It) (j : Nat) : (bad F x y).testBit j = (F.testBit j &&
    !((x.a ^^^ y.a ||| x.b ^^^ y.b) ||| (x.c ^^^ y.c ||| x.d ^^^ y.d)).testBit j) := by
  change (F ^^^ (F &&& _)).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases F.testBit j <;> simp
theorem bad_lt {F W : Nat} (h : F < 2^W) (x y : It) : bad F x y < 2^W :=
  Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt Nat.and_le_left h)

variable {T : Type} {W : Nat} {B : List Nat}
/-- hetzelfde voor één rij -/
noncomputable def vio1 (F : Nat) (G : T → It) (p : T → Bool) (ts : List T) : Nat :=
  List.rec 0 (fun x xs r => r ||| orL (fun y => ((p x).toNat &&& (p y).toNat) * bad F (G x) (G y)) xs) ts

theorem orL_map {Y Z : Type} (g : Y → Z) (f : Z → Nat) (l : List Y) : orL f (l.map g) = orL (fun y => f (g y)) l := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (Nat.lor (f (g y))) ih

theorem vio_is {F : Nat} (hF : F < 2^W) {G : T → It} {p : T → Nat → Bool} : ∀ ts : List T,
    (∀ t ∈ ts, Is W B (G t).v (fun b => (p t b).toNat)) → Is W B (vio F (ts.map G)) (fun b => vio1 F G (p · b) ts)
  | [], _ => zero_is B
  | t :: ts, h => by
    have r := vio_is hF ts fun s hs => h s (by simp [hs])
    refine Is.lor r ?_
    change Is W B (orL _ (ts.map G)) _
    rw [orL_map]
    refine orL_is ts fun s hs => ?_
    have a := (h t (by simp)).land (h s (by simp [hs]))
    refine a.mul (bad F (G t) (G s)) fun b _ => ?_
    have := bad_lt hF (G t) (G s)
    cases p t b <;> cases p s b <;> simp [Nat.two_pow_pos, this]

theorem vio1_bit {F : Nat} {G : T → It} {p : T → Bool} (j : Nat) : ∀ ts : List T,
    (vio1 F G p ts).testBit j = false ↔ (ts.filter p).Pairwise (fun t s => (bad F (G t) (G s)).testBit j = false)
  | [] => by simp [vio1]
  | t :: ts => by
    change (vio1 F G p ts ||| orL (fun y => ((p t).toNat &&& (p y).toNat) * bad F (G t) (G y)) ts).testBit j = false ↔ _
    rw [Nat.testBit_or, Bool.or_eq_false_iff, vio1_bit j ts, ← Bool.not_eq_true (Nat.testBit (orL _ _) _), orL_bit]
    cases a : p t with
    | false => simp [List.filter_cons, a]
    | true =>
      rw [List.filter_cons, a]
      simp only [ite_true, List.pairwise_cons, List.mem_filter]
      rw [and_comm]
      refine and_congr ?_ Iff.rfl
      constructor
      · rintro h s ⟨hs, ps⟩
        by_contra c
        exact h ⟨s, hs, by simpa [ps] using c⟩
      · rintro h ⟨s, hs, c⟩
        cases ps : p s with
        | false => simp [ps] at c
        | true => rw [ps] at c; simp [h s ⟨hs, ps⟩] at c

theorem rows_bit (top i : Nat) : ∀ xs : List Tint, (rowsGood top xs).testBit i = true ↔
    top.testBit i = true ∧ xs.Pairwise (fun x y => (x.diff y).testBit i = true)
  | [] => by simp [rowsGood]
  | x :: xs => by
    have ap : ∀ ys : List Tint, (apart top x ys).testBit i = true ↔ top.testBit i = true ∧ ∀ y ∈ ys, (x.diff y).testBit i = true := by
      intro ys
      induction ys with
      | nil => simp [apart]
      | cons y ys ih => rw [apart, Nat.testBit_and, Bool.and_eq_true, ih]; simp; tauto
    rw [rowsGood, Nat.testBit_and, Bool.and_eq_true, ap, rows_bit top i xs, List.pairwise_cons]; tauto

/-- links onder bit `n`, rechts erboven -/
noncomputable def comb (n x y : Nat) : Nat := Nat.lor (Nat.land x (Nat.sub (Nat.pow 2 n) 1)) (Nat.shiftLeft y n)
theorem comb_bit (n x y j : Nat) : (comb n x y).testBit j = if j < n then x.testBit j else y.testBit (j-n) := by
  change ((x &&& (2^n-1)) ||| (y <<< n)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft]
  by_cases h : j < n
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mp h]

abbrev Pt := Nat ⊕ Nat
variable (n : Nat) (c : Nat → Tint) (E : List Nat)
def valu (f : Bool) : Pt → Tint
  | .inl i => c (E.getD i 0)
  | .inr q => c (spoke f q)
def prs (b : Nat) : Pt → Bool
  | .inl i => b.testBit i
  | .inr q => !(pick E b).any (fun e => e.testBit q)
def points : List Pt := (List.range E.length).map .inl ++ (List.range 10).map .inr
noncomputable def mk (v : Nat) (l r : Tint) : It := ⟨v, comb n l.a r.a, comb n l.b r.b, comb n l.c r.c, comb n l.d r.d⟩
noncomputable def itm (V : Pt → Nat) (t : Pt) : It := mk n (V t) (valu c E false t) (valu c E true t)

theorem arm_eq (b : Nat) (f : Bool) : (arm (pick E b) f).map c = ((points E).filter (prs E b)).map (valu c E f) := by
  rw [arm, points, List.filter_append, List.filter_map, List.filter_map, List.map_append, List.map_append]
  simp only [List.map_map]
  congr 1
  rw [pick, List.map_map]; rfl

theorem bad_itm {F : Nat} (V : Pt → Nat) (t s : Pt) (j : Nat) (hF : F.testBit j = true) :
    (bad F (itm n c E V t) (itm n c E V s)).testBit j = false ↔
      if j < n then ((valu c E false t).diff (valu c E false s)).testBit j = true
      else ((valu c E true t).diff (valu c E true s)).testBit (j-n) = true := by
  rw [bad_bit, hF]
  simp only [itm, mk, Nat.testBit_or, Nat.testBit_xor, comb_bit, Tint.diff, Bool.true_and, Bool.not_eq_false']
  split <;> rfl

/-- het masker van een rij: alle kleuringen zonder botsing -/
theorem mask_eq (V : Pt → Nat) (b : Nat) :
    (2^(2*n)-1) ^^^ vio1 (2^(2*n)-1) (itm n c E V) (prs E b) (points E) = Sides.mask n (side c (pick E b)) := by
  apply Nat.eq_of_testBit_eq; intro j
  have lb := rowsBound n ((arm (pick E b) false).map c)
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [Sides.mask, side]
  rw [Nat.testBit_two_pow_mul_add _ lb]
  have key := vio1_bit (F := 2^(2*n)-1) (G := itm n c E V) (p := prs E b) j (points E)
  by_cases h2 : j < 2*n
  · have hF : (2^(2*n)-1).testBit j = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using h2
    simp only [bad_itm n c E V _ _ j hF] at key
    rw [decide_eq_true h2, Bool.true_xor, Bool.eq_iff_iff, Bool.not_eq_true', key]
    by_cases h : j < n
    · simp only [h, ite_true]
      rw [rows_bit, arm_eq, List.pairwise_map, Nat.testBit_two_pow_sub_one]
      simp [h]
    · simp only [h, ite_false]
      rw [rows_bit, arm_eq, List.pairwise_map, Nat.testBit_two_pow_sub_one]
      simp [show j - n < n by omega]
  · have hF : (2^(2*n)-1).testBit j = false := by rw [Nat.testBit_two_pow_sub_one]; simpa using h2
    have z : (vio1 (2^(2*n)-1) (itm n c E V) (prs E b) (points E)).testBit j = false := by
      rw [key]
      have all : ∀ l : List Pt, l.Pairwise (fun t s => (bad (2^(2*n)-1) (itm n c E V t) (itm n c E V s)).testBit j = false) := by
        intro l
        induction l with
        | nil => exact List.Pairwise.nil
        | cons x l ih => exact List.pairwise_cons.mpr ⟨fun y _ => by rw [bad_bit, hF]; rfl, ih⟩
      exact all _
    rw [z, decide_eq_false h2, ite_eq_right (by omega)]
    symm; simp only [Bool.xor_false]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowsBound n _) (Nat.pow_le_pow_right (by decide) (by omega)))

/-! Snelle opbouw -/
noncomputable def mapC {X α : Type} (F : X → (It → α) → α) (l : List X) : (List It → α) → α :=
  List.rec (fun k => k []) (fun a _ r k => F a fun x => r fun t => k (x :: t)) l
theorem mapC_eq {X α : Type} {F : X → (It → α) → α} {G : X → It} (h : ∀ a K, F a K = K (G a)) : ∀ (l : List X) (k : List It → α),
    mapC F l k = k (l.map G)
  | [], _ => rfl
  | a :: l, k => by
    change F a (fun x => mapC F l fun t => k (x :: t)) = _
    rw [h, mapC_eq h l]; rfl
noncomputable def mkC {α : Type} (v : Nat) (l r : Tint) (k : It → α) : α :=
  force v fun v => force (comb n l.a r.a) fun a => force (comb n l.b r.b) fun b => force (comb n l.c r.c) fun c =>
    force (comb n l.d r.d) fun d => k ⟨v, a, b, c, d⟩

noncomputable def vE (C o i : Nat) : Nat := Nat.land (Nat.shiftRight C i) o
noncomputable def vP (C o q : Nat) : Nat := Nat.xor o
  (orL (fun i => Bool.rec 0 (vE C o i) (Nat.beq (Nat.land (Nat.shiftRight (E.getD i 0) q) 1) 1)) (List.range E.length))
noncomputable def vA (C o : Nat) : Pt → Nat
  | .inl i => vE C o i
  | .inr q => vP E C o q

/-- de maskers van alle rijen in `B` -/
noncomputable def maskv {α : Type} (W : Nat) (B : List Nat) (K : Nat → Nat → α) : α :=
  whole W (fun b => Nat.land b (Nat.sub (Nat.pow 2 W) 1)) 11 B fun C => whole W (fun _ => 1) 11 B fun o =>
  force (Nat.sub (Nat.pow 2 (Nat.mul 2 n)) 1) fun F =>
  mapC (fun i k => mkC n (vE C o i) (c (E.getD i 0)) (c (E.getD i 0)) k) (List.range E.length) fun l1 =>
  mapC (fun q k => mkC n (vP E C o q) (c (spoke false q)) (c (spoke true q)) k) (List.range 10) fun l2 =>
  force (Nat.xor (Nat.mul o F) (vio F (l1 ++ l2))) fun M => K o M

theorem maskv_eq {α : Type} (hW : 2*n < W) (hm : E.length ≤ W) (K : Nat → Nat → α) :
    ∃ o M, maskv n c E W B K = K o M ∧ Is W B o (fun _ => 1) ∧ Is W B M (fun b => Sides.mask n (side c (pick E b))) := by
  let C := pk W (fun b => Nat.land b (Nat.sub (Nat.pow 2 W) 1)) B
  let o := pk W (fun _ => 1) B
  have hF : 2^(2*n)-1 < 2^W := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  have ho : Is W B o (fun _ => 1) := Is.of _ fun _ _ => Nat.one_lt_two_pow (by omega)
  have hC : Is W B C (fun b => Nat.land b (2^W-1)) := Is.of _ fun b _ =>
    Nat.lt_of_le_of_lt (Nat.and_le_right : b &&& (2^W-1) ≤ _) (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have hE (i : Nat) (hi : i < E.length) : Is W B (vE C o i) (fun b => (b.testBit i).toNat) := by
    have := hC.field i 1 (by omega) (Nat.one_lt_two_pow (by omega)) ho
    refine ⟨this.1.trans (pk_congr fun b _ => ?_), fun b _ => Nat.lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega))⟩
    have t : (((b &&& (2^W-1)) >>> i) &&& 1) = (b.testBit i).toNat := by
      have : (b &&& (2^W-1)).testBit i = b.testBit i := by
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [show i < W by omega]
      rw [← this, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one ((b &&& (2^W-1)) / 2^i) with h | h <;> rw [h] <;> rfl
    exact t
  have one_or (x : Bool) : 1 ^^^ x.toNat = (!x).toNat := by cases x <;> rfl
  have hP (q : Nat) : Is W B (vP E C o q) (fun b => (prs E b (.inr q)).toNat) := by
    have g := orL_is (W := W) (l := B) (V := fun i => Bool.rec 0 (vE C o i) (Nat.beq (Nat.land (Nat.shiftRight (E.getD i 0) q) 1) 1))
      (f := fun i b => ((E.getD i 0).testBit q && b.testBit i).toNat) (List.range E.length) (fun i hi => by
        have hi := List.mem_range.mp hi
        have e : Nat.beq (Nat.land (Nat.shiftRight (E.getD i 0) q) 1) 1 = (E.getD i 0).testBit q := by
          change Nat.beq ((E.getD i 0 >>> q) &&& 1) 1 = _
          rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (E.getD i 0 / 2^q) with h | h <;> rw [h] <;> rfl
        simp only [e]
        cases (E.getD i 0).testBit q with
        | false => exact zero_is B
        | true => simpa using hE i hi)
    have r := ho.xor g
    refine ⟨r.1.trans (pk_congr fun b _ => ?_), fun b _ => Nat.lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega))⟩
    have s : orL (fun i => ((E.getD i 0).testBit q && b.testBit i).toNat) (List.range E.length) =
        ((pick E b).any (fun e => e.testBit q)).toNat := by
      have gen : ∀ l : List Nat, orL (fun i => ((E.getD i 0).testBit q && b.testBit i).toNat) l =
          (((l.filter b.testBit).map (E.getD · 0)).any (fun e => e.testBit q)).toNat := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ih =>
          change ((E.getD i 0).testBit q && b.testBit i).toNat ||| orL _ l = _
          rw [ih, List.filter_cons]
          cases b.testBit i <;> cases h : (E.getD i 0).testBit q <;>
            simp only [ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.any_cons, h, Bool.true_or, Bool.false_or] <;>
            cases ((l.filter b.testBit).map (E.getD · 0)).any (fun e => e.testBit q) <;> rfl
      exact gen _
    exact (congrArg (1 ^^^ ·) s).trans (one_or _)
  have hA (t : Pt) (ht : t ∈ points E) : Is W B (itm n c E (vA E C o) t).v (fun b => (prs E b t).toNat) := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; exact hE i (List.mem_range.mp hi)
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h; exact hP q
  have vi := vio_is hF (G := itm n c E (vA E C o)) (p := fun t b => prs E b t) (points E) hA
  have res := (ho.const (2^(2*n)-1) hF).xor vi
  refine ⟨o, _, ?_, ho, res.1.trans (pk_congr fun b _ => mask_eq n c E _ b), fun b hb => ?_⟩
  · rw [maskv, whole_eq, whole_eq, force_eq, mapC_eq (G := fun i => itm n c E (vA E C o) (.inl i)) (fun i K => by simp only [mkC, force_eq]; rfl),
      mapC_eq (G := fun q => itm n c E (vA E C o) (.inr q)) (fun i K => by simp only [mkC, force_eq]; rfl), force_eq]
    have : (points E).map (itm n c E (vA E C o)) = (List.range E.length).map (fun i => itm n c E (vA E C o) (.inl i)) ++
        (List.range 10).map (fun q => itm n c E (vA E C o) (.inr q)) := by
      rw [points, List.map_append, List.map_map, List.map_map]; rfl
    rw [this]; rfl
  · have := res.2 b hb
    have e := mask_eq n c E (vA E C o) b
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) this
end
end EFL13M33Three.Cross.Quick

/-! Deel 3: elk paar heeft een gemeenschappelijke bit; terug naar `rect`, `matrix` en de rijentabel. -/
namespace EFL13M33Three.Cross.Quick
section
open EFLLanes Grid

/-- lees de stroken van `V` een voor een uit en toets ze -/
noncomputable def each {X : Type} (W top : Nat) (P : Nat → Bool) (l : List X) : Nat → Bool :=
  List.rec (fun _ => true) (fun _ _ r V => force (Nat.land V top) fun y => Bool.rec false (r (Nat.shiftRight V W)) (P y)) l
theorem each_ok {X : Type} {W : Nat} {P : Nat → Bool} {g : X → Nat} : ∀ l : List X, (∀ x ∈ l, g x < 2^W) →
    each W (2^W-1) P l (pk W g l) = true → ∀ x ∈ l, P (g x) = true
  | [], _, _ => by simp
  | x :: l, b, h => by
    change (force (Nat.land (pk W g (x :: l)) (2^W-1)) fun y => (Bool.rec false (each W (2^W-1) P l (Nat.shiftRight (pk W g (x :: l)) W)) (P y) : Bool)) = true at h
    have bx := b x (by simp)
    have e : Nat.land (pk W g (x :: l)) (2^W-1) = g x := by
      change pk W g (x :: l) &&& (2^W-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, pk_cons, Nat.mul_add_mod, Nat.mod_eq_of_lt bx]
    have t : Nat.shiftRight (pk W g (x :: l)) W = pk W g l := by
      change pk W g (x :: l) >>> W = _
      rw [Nat.shiftRight_eq_div_pow, pk_cons, Nat.mul_add_div (Nat.two_pow_pos W), Nat.div_eq_of_lt bx, Nat.add_zero]
    rw [force_eq, e, t] at h
    cases p : P (g x) with
    | false => rw [p] at h; cases h
    | true =>
      rw [p] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact p
      · exact each_ok l (fun z hz => b z (by simp [hz])) h y hy

/-- `y` deelt een bit met elke strook van `M` -/
noncomputable def meets (M o F H y : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.land M (Nat.mul o y)) F) H) H
theorem meets_ok {X : Type} {d : Nat} {l : List X} {M o y : Nat} {f : X → Nat} (hM : Is (d+1) l M f) (ho : Is (d+1) l o (fun _ => 1))
    (hf : ∀ x ∈ l, f x < 2^d) (hy : y < 2^(d+1)) (h : meets M o (Nat.mul o (2^d-1)) (Nat.mul o (2^d)) y = true) : ∀ x ∈ l, f x &&& y ≠ 0 := by
  have p := Nat.two_pow_pos d
  have e : 2^(d+1) = 2^d + 2^d := by rw [Nat.pow_succ]; omega
  have hF := ho.const (2^d-1) (by omega)
  have hH := ho.const (2^d) (by omega)
  have a := (((hM.land (ho.const y hy)).add hF (fun x hx => by
    have := Nat.lt_of_le_of_lt (Nat.and_le_left : f x &&& y ≤ f x) (hf x hx); omega)).land hH).eq hH (Nat.eq_of_beq_eq_true h)
  intro x hx z
  have a := a x hx
  rw [z, Nat.zero_add] at a
  have : (2^d-1) &&& 2^d = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases q : d = j
    · subst q; simp
    · simp [q]
  omega

/-- links en rechts verwisselen, in alle stroken -/
noncomputable def turnv (n M f : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land M f) n) (Nat.land (Nat.shiftRight M n) f)
theorem turn_bits {n w : Nat} (hw : w < 2^(2*n)) : ((w &&& (2^n-1)) * 2^n) ||| ((w >>> n) &&& (2^n-1)) = turn n w := by
  have q : w / 2^n < 2^n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.two_mul]; exact hw
  rw [turn, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt q]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_two_pow_mul_add _ q, Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
  by_cases h : j < n
  · simp [h, Nat.not_le.mpr h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp h)))]
    simp [h, Nat.not_lt.mp h]
theorem turn_lt {n w : Nat} (hw : w < 2^(2*n)) : turn n w < 2^(2*n) := by
  have q : w / 2^n < 2^n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.two_mul]; exact hw
  have r := Nat.mod_lt w (Nat.two_pow_pos n)
  have := Nat.mul_le_mul_left (2^n) (show w % 2^n + 1 ≤ 2^n from r)
  rw [turn, Nat.two_mul, Nat.pow_add]
  rw [Nat.mul_add, Nat.mul_one] at this; omega
theorem turnv_is {X : Type} {n : Nat} {l : List X} {M o : Nat} {f : X → Nat} (hM : Is (2*n+1) l M f) (ho : Is (2*n+1) l o (fun _ => 1))
    (hf : ∀ x ∈ l, f x < 2^(2*n)) : Is (2*n+1) l (turnv n M (Nat.mul o (2^n-1))) (fun x => turn n (f x)) := by
  have p := Nat.two_pow_pos n
  have le : 2^n - 1 < 2^(2*n+1-n) := Nat.lt_of_lt_of_le (Nat.sub_lt p (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hg := ho.const (2^n-1) (Nat.lt_of_lt_of_le le (Nat.pow_le_pow_right (by decide) (by omega)))
  have a := ((hM.land hg).shl n (fun x _ => by
    have : f x &&& (2^n-1) < 2^n := Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt p (by decide))
    calc _ < 2^n * 2^n := Nat.mul_lt_mul_of_pos_right this p
      _ = 2^(n+n) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega))).lor (hM.field n (2^n-1) (by omega) le hg)
  refine ⟨a.1.trans (pk_congr fun x hx => turn_bits (hf x hx)), fun x hx => Nat.lt_of_lt_of_le (turn_lt (hf x hx)) (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-! Terug naar de bestaande toets. -/
theorem accept_all {b x : Nat} (hx : x < 2^b) : ∀ ys : List Nat, (∀ y ∈ ys, y < 2^(b+1) ∧ x &&& y ≠ 0) →
    accept b ys.length x (pack b ys) = true
  | [], _ => by simp [accept, repeatBit, pack]
  | y :: ys, h => by
    have ih := accept_all hx ys fun z hz => h z (by simp [hz])
    obtain ⟨hy, nz⟩ := h y (by simp)
    have pos := Nat.two_pow_pos b
    have e : 2^(b+1) = 2^b*2 := Nat.pow_succ _ _
    have mid : 2^b < 2^(b+1) := by omega
    have small : x &&& y < 2^b := Nat.lt_of_le_of_lt Nat.and_le_left hx
    have guard : (x &&& y)+(2^b-1) < 2^(b+1) := by omega
    simp only [accept, beq_iff_eq, List.length_cons, pack, repeatStep] at ih ⊢
    rw [band _ _ (Nat.lt_trans hx mid) hy, Nat.add_add_add_comm, ← Nat.mul_add, band _ _ guard mid, ih]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, x &&& y = k + 1 := ⟨(x &&& y) - 1, by omega⟩
    have s : (x &&& y) + (2^b-1) = 2^b * 1 + k := by omega
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, s, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow]
    by_cases q : b = j
    · subst q; simp
    · simp [q]
theorem cross_all {b : Nat} {xs : List Nat} {ys : List (List Nat)} (hx : ∀ x ∈ xs, x < 2^b) (hy : ∀ y ∈ ys.flatten, y < 2^(b+1))
    (h : ∀ x ∈ xs, ∀ y ∈ ys.flatten, x &&& y ≠ 0) : crossCheck b xs ys = true := by
  rw [crossCheck, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun y hm => decide_eq_true (hy y (List.mem_flatten.mpr ⟨r, hr, hm⟩)),
    List.all_eq_true.mpr fun x hm => ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (hx x hm), List.all_eq_true.mpr fun r hr => accept_all (hx x hm) r fun y hz => ?_⟩
  have : y ∈ ys.flatten := List.mem_flatten.mpr ⟨r, hr, hz⟩
  exact ⟨hy y this, h x hm y this⟩

theorem both {a b : Bool} (h : (Bool.rec false a b : Bool) = true) : b = true ∧ a = true := by cases b <;> simp_all

noncomputable def pairs (n o1 M1 o2 M2 : Nat) (B2 : List Nat) : Bool :=
  force (Nat.mul o1 (Nat.sub (Nat.pow 2 (Nat.mul 2 n)) 1)) fun F => force (Nat.mul o1 (Nat.pow 2 (Nat.mul 2 n))) fun H =>
  force (turnv n M2 (Nat.mul o2 (Nat.sub (Nat.pow 2 n) 1))) fun V =>
  force (Nat.sub (Nat.pow 2 (Nat.succ (Nat.mul 2 n))) 1) fun top =>
    each (Nat.succ (Nat.mul 2 n)) top (meets M1 o1 F H) B2 V
theorem pairs_ok {n o1 M1 o2 M2 : Nat} {B1 B2 : List Nat} {f g : Nat → Nat} (h1 : Is (2*n+1) B1 M1 f) (u1 : Is (2*n+1) B1 o1 (fun _ => 1))
    (h2 : Is (2*n+1) B2 M2 g) (u2 : Is (2*n+1) B2 o2 (fun _ => 1)) (b1 : ∀ x ∈ B1, f x < 2^(2*n)) (b2 : ∀ x ∈ B2, g x < 2^(2*n))
    (h : pairs n o1 M1 o2 M2 B2 = true) : ∀ x ∈ B1, ∀ y ∈ B2, f x &&& turn n (g y) ≠ 0 := by
  simp only [pairs, force_eq] at h
  have t := turnv_is h2 u2 b2
  intro x hx y hy
  have := each_ok (W := 2*n+1) (g := fun x => turn n (g x)) (P := meets M1 o1 (Nat.mul o1 (2^(2*n)-1)) (Nat.mul o1 (2^(2*n)))) B2 t.2
    (by rw [← t.1]; exact h) y hy
  exact meets_ok h1 u1 b1 (t.2 y hy) this x hx

theorem mask_lt (n : Nat) (s : Sides) : s.mask n < 2^(2*n) := by
  have a := rowsBound n s.left
  have b := rowsBound n s.right
  have := Nat.mul_le_mul_left (2^n) (show rowsGood (2^n-1) s.right + 1 ≤ 2^n from b)
  simp only [Sides.mask]
  rw [Nat.two_mul, Nat.pow_add]; rw [Nat.mul_add, Nat.mul_one] at this; omega

noncomputable def rectQ (n : Nat) (c : Nat → Tint) (E : List Nat) (l r : Nat) : Bool :=
  Bool.rec false (codes E l fun B1 => codes E r fun B2 => maskv n c E (Nat.succ (Nat.mul 2 n)) B1 fun o1 M1 =>
    maskv n c E (Nat.succ (Nat.mul 2 n)) B2 fun o2 M2 => pairs n o1 M1 o2 M2 B2) (Nat.ble E.length (Nat.succ (Nat.mul 2 n)))

theorem masks_cl (n : Nat) (c : Nat → Tint) (E : List Nat) (k : Nat) :
    masksFor n c E k = (cl E k).map (fun b => Sides.mask n (side c (pick E b))) := by
  rw [masksFor, rowList, select_cl, List.map_map, List.map_map]; rfl

theorem unblock' (n : Nat) (ys : List Nat) : ((blocks 70 ys).map (List.map (turn n))).flatten = ys.map (turn n) := by
  rw [← List.map_flatten, unblock]

/-- eindstelling voor `rect`, ook voor een deel van de linkerrijen -/
theorem rect_part {n : Nat} {c : Nat → Tint} {E : List Nat} {l r : Nat} {xs : List Nat} (sub : ∀ x ∈ xs, x ∈ masksFor n c E l)
    (h : rectQ n c E l r = true) : rect n xs (masksFor n c E r) = true := by
  obtain ⟨sz, h⟩ := both h
  have sz : E.length ≤ 2*n+1 := Nat.le_of_ble_eq_true sz
  simp only [codes_eq] at h
  obtain ⟨o1, M1, e1, u1, m1⟩ := maskv_eq n c E (W := 2*n+1) (B := cl E l) (by omega) sz (fun o1 M1 =>
    maskv n c E (Nat.succ (Nat.mul 2 n)) (cl E r) fun o2 M2 => pairs n o1 M1 o2 M2 (cl E r))
  obtain ⟨o2, M2, e2, u2, m2⟩ := maskv_eq n c E (W := 2*n+1) (B := cl E r) (by omega) sz (fun o2 M2 => pairs n o1 M1 o2 M2 (cl E r))
  have ok := pairs_ok m1 u1 m2 u2 (fun _ _ => mask_lt _ _) (fun _ _ => mask_lt _ _) (e2 ▸ e1 ▸ h)
  have hl : ∀ x ∈ xs, ∃ b ∈ cl E l, Sides.mask n (side c (pick E b)) = x := fun x hx => by
    have := sub x hx; rw [masks_cl] at this; exact List.mem_map.mp this
  have hr : ∀ y ∈ masksFor n c E r, ∃ b ∈ cl E r, Sides.mask n (side c (pick E b)) = y := fun y hy => by
    rw [masks_cl] at hy; exact List.mem_map.mp hy
  rw [rect, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun y hy => decide_eq_true ?_, cross_all (fun x hx => ?_) (fun y hy => ?_) (fun x hx y hy => ?_)⟩
  · obtain ⟨b, _, rfl⟩ := hr y hy; exact mask_lt _ _
  · obtain ⟨b, _, rfl⟩ := hl x hx; exact mask_lt _ _
  · rw [unblock'] at hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨b, _, rfl⟩ := hr z hz
    exact Nat.lt_of_lt_of_le (turn_lt (mask_lt _ _)) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [unblock'] at hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨b, hb, rfl⟩ := hr z hz
    obtain ⟨a, ha, rfl⟩ := hl x hx
    exact ok a ha b hb
theorem rect_quick {n : Nat} {c : Nat → Tint} {E : List Nat} {l r : Nat} (h : rectQ n c E l r = true) :
    rect n (masksFor n c E l) (masksFor n c E r) = true := rect_part (fun _ h => h) h

/-- alle getallen passen onder `2^d` -/
noncomputable def under (top : Nat) (l : List Nat) : Bool := List.rec true (fun a _ r => Bool.rec false r (Nat.ble a top)) l
theorem under_ok {d : Nat} : ∀ {l : List Nat}, under (2^d-1) l = true → ∀ x ∈ l, x < 2^d
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨p, q⟩ := both h
    have p := Nat.le_of_ble_eq_true p
    have := Nat.two_pow_pos d
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact under_ok q x hx
noncomputable def matrixQ (n : Nat) (xs : List Nat) : Bool :=
  Bool.rec false (whole (Nat.succ (Nat.mul 2 n)) (fun x => x) 11 xs fun M => whole (Nat.succ (Nat.mul 2 n)) (fun _ => 1) 11 xs fun o =>
    pairs n o M o M xs) (force (Nat.sub (Nat.pow 2 (Nat.mul 2 n)) 1) fun top => under top xs)
theorem matrix_quick {n : Nat} {rows : List (List Nat)} (h : matrixQ n rows.flatten = true) : matrix n rows = true := by
  obtain ⟨b, h⟩ := both h
  rw [force_eq] at b
  have b := under_ok (d := 2*n) b
  rw [whole_eq, whole_eq] at h
  have wide {x : Nat} (hx : x < 2^(2*n)) : x < 2^(2*n+1) := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  have m : Is (2*n+1) rows.flatten _ (fun x => x) := Is.of _ fun x hx => wide (b x hx)
  have u : Is (2*n+1) rows.flatten _ (fun _ => 1) := Is.of _ fun _ _ => Nat.one_lt_two_pow (by omega)
  have ok := pairs_ok m u m u b b h
  have fl : (rows.map (List.map (turn n))).flatten = rows.flatten.map (turn n) := List.map_flatten.symm
  refine cross_all b (fun y hy => ?_) (fun x hx y hy => ?_) <;> rw [fl] at hy <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  · exact wide (turn_lt (b z hz))
  · exact ok x hx z hz

theorem pk_inj2 {X : Type} {W : Nat} {f : X → Nat} : ∀ {l : List X} {ys : List Nat}, l.length = ys.length → (∀ x ∈ l, f x < 2^W) →
    (∀ y ∈ ys, y < 2^W) → pk W f l = pk W (fun x => x) ys → l.map f = ys
  | [], [], _, _, _, _ => rfl
  | x :: l, y :: ys, e, hf, hy, h => by
    rw [pk_cons, pk_cons] at h
    have a := hf x (by simp)
    have b := hy y (by simp)
    have q : f x = y := by
      have t : (2^W * pk W f l + f x) % 2^W = (2^W * pk W (fun x => x) ys + y) % 2^W := by rw [h]
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at t
    have t : pk W f l = pk W (fun x => x) ys := by
      rw [q] at h; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos W) (Nat.add_right_cancel h)
    rw [List.map_cons, q, pk_inj2 (by simpa using e) (fun z hz => hf z (by simp [hz])) (fun z hz => hy z (by simp [hz])) t]
noncomputable def tagsK (n : Nat) (ys : List Nat) (_o M : Nat) : Bool :=
  whole (Nat.succ (Nat.mul 2 n)) (fun x => x) 11 ys fun V => Bool.rec false (Nat.beq M V)
    (force (Nat.sub (Nat.pow 2 (Nat.succ (Nat.mul 2 n))) 1) fun top => under top ys)
noncomputable def tagsQ (n : Nat) (c : Nat → Tint) (E ys : List Nat) : Bool :=
  Bool.rec false (codes E 3 fun B => Bool.rec false (maskv n c E (Nat.succ (Nat.mul 2 n)) B (tagsK n ys))
    (Nat.beq B.length ys.length)) (Nat.ble E.length (Nat.succ (Nat.mul 2 n)))
theorem tags_quick {n : Nat} {c : Nat → Tint} {E ys : List Nat} (h : tagsQ n c E ys = true) :
    (trays c E).map (Sides.mask n) = ys := by
  obtain ⟨sz, h⟩ := both h
  have sz : E.length ≤ 2*n+1 := Nat.le_of_ble_eq_true sz
  rw [codes_eq] at h
  obtain ⟨len, h⟩ := both h
  have len := Nat.eq_of_beq_eq_true len
  obtain ⟨o, M, e, _, m⟩ := maskv_eq n c E (W := 2*n+1) (B := cl E 3) (by omega) sz (tagsK n ys)
  have h : tagsK n ys o M = true := e.symm.trans h
  rw [tagsK] at h
  rw [whole_eq] at h
  obtain ⟨bd, h⟩ := both h
  rw [force_eq] at bd
  have := pk_inj2 len m.2 (under_ok (d := 2*n+1) bd) (m.1.symm.trans (Nat.eq_of_beq_eq_true h))
  rw [← this, trays, select_cl, List.map_map, List.map_map]; rfl
end
end EFL13M33Three.Cross.Quick

