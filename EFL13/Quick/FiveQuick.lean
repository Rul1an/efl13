module
public import EFL13.M33Three.FiveResolution
public import EFL13.Quick.PopCount
/-!
# `clauseBook` en `listed` met getallen

Per kleur staat in een strook van acht bits welke punten al bezet zijn.
-/
@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset EFLOuter8 EFLMask EFLQuick
namespace Quick

noncomputable def col (code x : Nat) : Nat := Nat.mod (Nat.land (Nat.shiftRight code (Nat.mul 3 x)) 7) 7
noncomputable def hits (u acc : Nat) : Bool :=
  allL (fun c => Bool.rec true false (Nat.beq (Nat.land (Nat.shiftRight acc (Nat.mul 8 c)) u) 0)) [0,1,2,3,4,5,6]
noncomputable def run (u code : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (fun acc => hits u acc) (fun x _ r acc => Bool.rec
    (Bool.rec false (r (Nat.lor acc (Nat.shiftLeft x (Nat.mul 8 (col code x)))))
      (Nat.beq (Nat.land (Nat.shiftRight acc (Nat.mul 8 (col code x))) x) 0))
    (r acc) (Nat.beq x u)) l
noncomputable def links (cs : Links) : Nat := List.rec 0 (fun c _ r => Nat.lor (Nat.pow 2 (Nat.add (Nat.mul 256 c.1) c.2)) r) cs
/-- elk paar met dezelfde kleur staat in de lijst -/
noncomputable def linked (B code : Nat) (l : List Nat) : Bool :=
  List.rec true (fun a l r => Bool.rec false r
    (allL (fun b => Bool.rec true (Bool.rec (has B (Nat.add (Nat.mul 256 b) a)) true (has B (Nat.add (Nat.mul 256 a) b)))
      (Nat.beq (col code a) (col code b))) l)) l
/-- alleen de blokken van twee punten -/
noncomputable def twos (l : List Nat) : List Nat :=
  List.rec [] (fun a _ r => Bool.rec r (a :: r) (Nat.beq (pc a) 2)) l
noncomputable def book (s : List Nat) (u code : Nat) (cs : Links) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Bool.rec false (linked (links cs) code (twos s)) (allL (fun c : Nat × Nat => Nat.ble c.2 255) cs)) (run u code s 0)) (Nat.beq (pc u) 3)) (anyL (Nat.beq u) s)) (allL (fun x => Nat.ble x 255) s)
noncomputable def list (p v w : Nat) (cs : Links) : List Nat → Bool :=
  List.rec (fun _ => true) (fun c _ r is => List.rec false (fun i is' _ =>
    Bool.rec false (Bool.rec false (Bool.rec false (r is') (Nat.beq (Nat.land (Nat.shiftRight w (Nat.mul 8 i)) 255) c.2))
      (Nat.beq (Nat.land (Nat.shiftRight v (Nat.mul 8 i)) 255) c.1)) (has p i)) is) cs

theorem col_eq (code x : Nat) : (shade code x).val = col code x := by
  change (code >>> (3*x)) % 8 % 7 = ((code >>> (3*x)) &&& 7) % 7
  rw [show (7 : Nat) = 2^3-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem col_lt (code x : Nat) : col code x < 7 := Nat.mod_lt _ (by decide)
theorem shade_iff {code x y : Nat} : shade code x = shade code y ↔ col code x = col code y := by
  rw [Fin.ext_iff, col_eq, col_eq]

theorem links_iff (cs : Links) (m : Nat) : has (links cs) m = true ↔ ∃ c ∈ cs, 256 * c.1 + c.2 = m := by
  rw [has_iff]
  induction cs with
  | nil => simp [links]
  | cons a l ih =>
    change (2^(256*a.1+a.2) ||| links l).testBit m = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
    refine (or_congr Iff.rfl ih).trans ?_
    simp

theorem twos_iff (l : List Nat) (a : Nat) : a ∈ twos l ↔ a ∈ l ∧ pc a = 2 := by
  induction l with
  | nil => simp [twos]
  | cons x l ih =>
    have r : twos (x :: l) = if Nat.beq (pc x) 2 = true then x :: twos l else twos l := by
      change (Bool.rec (twos l) (x :: twos l) (Nat.beq (pc x) 2) : List Nat) = _
      cases Nat.beq (pc x) 2 <;> rfl
    rw [r]
    by_cases h : pc x = 2
    · rw [ite_eq_left (by rw [h]; rfl), List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr a, b⟩
      · rintro ⟨rfl | a, b⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, b⟩
    · rw [ite_eq_right (fun q => h (Nat.eq_of_beq_eq_true q)), ih, List.mem_cons]
      constructor
      · rintro ⟨a, b⟩; exact ⟨Or.inr a, b⟩
      · rintro ⟨rfl | a, b⟩
        · exact absurd b h
        · exact ⟨a, b⟩

/-- een strook van acht bits raakt alleen zichzelf -/
theorem lane {x u c d : Nat} (hx : x < 256) (hu : u < 256) (ne : c ≠ d) : ((x <<< (8*c)) >>> (8*d)) &&& u = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hj : j < 8
  · by_cases g : 8*d + j ≥ 8*c
    · have : x.testBit (8*d+j-8*c) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x < 2^8 from hx) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
    · simp [g]
  · have : u.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u < 2^8 from hu) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem run_ok (u code : Nat) (hu : u < 256) (l : List Nat) (hl : ∀ x ∈ l, x < 256) : ∀ acc, run u code l acc = true →
    (∀ x ∈ l, x ≠ u → (acc >>> (8 * col code x)) &&& x = 0) ∧
    l.Pairwise (fun x y => x ≠ u → y ≠ u → col code x = col code y → x &&& y = 0) ∧
    ∀ c < 7, (acc >>> (8*c)) &&& u ≠ 0 ∨ ∃ x ∈ l, x ≠ u ∧ col code x = c ∧ x &&& u ≠ 0 := by
  induction l with
  | nil =>
    intro acc h
    refine ⟨by simp, List.Pairwise.nil, fun c hc => Or.inl ?_⟩
    have h : hits u acc = true := h
    have mc : c ∈ [0,1,2,3,4,5,6] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have t := not_rec ((allL_iff _ _).mp h c mc)
    intro e
    have t : Nat.beq ((acc >>> (8*c)) &&& u) 0 = false := t
    rw [e] at t; cases t
  | cons x l ih =>
    intro acc h
    have ih := ih fun y hy => hl y (by simp [hy])
    by_cases e : x = u
    · have h : run u code l acc = true := by
        change (Bool.rec _ (run u code l acc) (Nat.beq x u) : Bool) = true at h
        rw [e, Nat.beq_refl] at h; exact h
      obtain ⟨a, b, c⟩ := ih acc h
      refine ⟨fun y hy ne => ?_, List.pairwise_cons.mpr ⟨fun y _ ne => absurd e ne, b⟩, fun d hd => ?_⟩
      · rcases List.mem_cons.mp hy with q | hy
        · exact absurd (q.trans e) ne
        · exact a y hy ne
      · rcases c d hd with q | ⟨y, hy, q⟩
        · exact Or.inl q
        · exact Or.inr ⟨y, by simp [hy], q⟩
    · have h : (Bool.rec false (run u code l (acc ||| (x <<< (8 * col code x)))) (Nat.beq ((acc >>> (8 * col code x)) &&& x) 0) : Bool) = true := by
        change (Bool.rec _ (run u code l acc) (Nat.beq x u) : Bool) = true at h
        rw [show Nat.beq x u = false from by
          cases q : Nat.beq x u with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true q) e] at h
        exact h
      obtain ⟨p, q⟩ := and_rec h
      have p : (acc >>> (8 * col code x)) &&& x = 0 := Nat.eq_of_beq_eq_true p
      obtain ⟨a, b, c⟩ := ih _ q
      have hx := hl x (by simp)
      have split : ∀ y ∈ l, y ≠ u → (acc >>> (8 * col code y)) &&& y = 0 ∧ ((x <<< (8 * col code x)) >>> (8 * col code y)) &&& y = 0 := by
        intro y hy ne
        have := a y hy ne
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at this
        exact Nat.or_eq_zero_iff.mp this
      refine ⟨fun y hy ne => ?_, List.pairwise_cons.mpr ⟨fun y hy _ ne eq => ?_, b⟩, fun d hd => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact p
        · exact (split y hy ne).1
      · have := (split y hy ne).2
        rwa [← eq, Nat.shiftLeft_shiftRight] at this
      · rcases c d hd with q | ⟨y, hy, q⟩
        · rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at q
          by_cases z : (acc >>> (8*d)) &&& u = 0
          · right
            rw [z, Nat.zero_or] at q
            by_cases k : col code x = d
            · refine ⟨x, by simp, e, k, ?_⟩
              rwa [k, Nat.shiftLeft_shiftRight] at q
            · exact absurd (lane hx hu k) q
          · exact Or.inl z
        · exact Or.inr ⟨y, by simp [hy], q⟩

theorem linked_ok {B code : Nat} (l : List Nat) (h : linked B code l = true) :
    l.Pairwise (fun a b => col code a = col code b → has B (256*a+b) = true ∨ has B (256*b+a) = true) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨p, q⟩ := and_rec h
    rw [allL_iff] at p
    refine List.pairwise_cons.mpr ⟨fun b hb e => ?_, ih q⟩
    have := p b hb
    rw [e, Nat.beq_refl] at this
    exact or_rec this
end Quick

theorem clauseBook.of_quick {s : List Nat} {u code : Nat} {cs : Links} (h : Quick.book s u code cs = true) :
    clauseBook s u code cs := by
  obtain ⟨h1, h⟩ := and_rec h
  obtain ⟨h2, h⟩ := and_rec h
  obtain ⟨h3, h⟩ := and_rec h
  obtain ⟨h4, h⟩ := and_rec h
  obtain ⟨h6, h5⟩ := and_rec h
  have lt : ∀ x ∈ s, x < 256 := fun x hx => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ((allL_iff _ _).mp h1 x hx))
  have mu : u ∈ s := by
    obtain ⟨a, ha, e⟩ := (anyL_iff _ _).mp h2
    exact Nat.eq_of_beq_eq_true e ▸ ha
  have hu := lt u mu
  obtain ⟨_, pw, hit⟩ := Quick.run_ok u code hu s lt 0 h4
  have size (x : Nat) (hx : x < 256) : (decode 8 x).card = pc x := card_decode_lt 8 x (by decide) hx
  refine ⟨⟨lt, mu, ?_, ?_, by simp, ?_⟩, ?_⟩
  · rw [size u hu]; exact Nat.eq_of_beq_eq_true h3
  · intro x hx y hy xu yu ne meet e
    exact meet (pw_mem (R := fun x y => x ≠ u → y ≠ u → Quick.col code x = Quick.col code y → x &&& y = 0)
      (fun a b f p q r => by rw [Nat.and_comm]; exact f q p r.symm) pw x hx y hy ne xu yu (Quick.shade_iff.mp e))
  · intro c
    rcases hit c.val c.isLt with q | ⟨x, hx, ne, e, m⟩
    · simp at q
    · exact ⟨x, hx, ne, Fin.ext ((Quick.col_eq code x).trans e), m⟩
  · intro a ha b hb ne e ca cb
    rw [size a (lt a ha)] at ca
    rw [size b (lt b hb)] at cb
    have get (x y : Nat) (hx : x < 256) (hy : y < 256) (h : has (Quick.links cs) (256*x+y) = true) (ok : ∀ c ∈ cs, c.2 < 256) : (x, y) ∈ cs := by
      obtain ⟨c, hc, e⟩ := (Quick.links_iff _ _).mp h
      have := ok c hc
      obtain rfl : c = (x, y) := Prod.ext (by omega) (by omega)
      exact hc
    have := pw_mem (R := fun a b => Quick.col code a = Quick.col code b → has (Quick.links cs) (256*a+b) = true ∨ has (Quick.links cs) (256*b+a) = true)
      (fun a b f p => (f p.symm).symm) (Quick.linked_ok _ h5) a ((Quick.twos_iff _ _).mpr ⟨ha, ca⟩) b ((Quick.twos_iff _ _).mpr ⟨hb, cb⟩) ne (Quick.shade_iff.mp e)
    have ok : ∀ c ∈ cs, c.2 < 256 := fun c hc =>
      Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ((allL_iff _ _).mp h6 c hc))
    rcases this with q | q
    · exact Or.inl (get a b (lt a ha) (lt b hb) q ok)
    · exact Or.inr (get b a (lt b hb) (lt a ha) q ok)

theorem Res.listed.of_quick {p v w : Nat} : ∀ {cs : Links} {is : List Nat}, Quick.list p v w cs is = true → Res.listed p v w cs is
  | [], _, _ => by intro c hc; simp at hc
  | _ :: _, [], h => by cases h
  | c :: cs, i :: is, h => by
    obtain ⟨a, h⟩ := and_rec h
    obtain ⟨b, h⟩ := and_rec h
    obtain ⟨d, h⟩ := and_rec h
    have b : (v >>> (8*i)) &&& 255 = c.1 := Nat.eq_of_beq_eq_true b
    have d : (w >>> (8*i)) &&& 255 = c.2 := Nat.eq_of_beq_eq_true d
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨i, by simp, (has_iff _ _).mp a, ?_⟩
      rw [show (255 : Nat) = 2^8-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at b d
      exact Prod.ext b d
    · obtain ⟨j, hj, e⟩ := Res.listed.of_quick h x hx
      exact ⟨j, by simp [hj], e⟩
end EFL13M33Three.Vacancy
