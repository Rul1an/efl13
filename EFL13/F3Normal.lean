module
public import EFL13.F3Standard
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

/-! Normal form: three fives and `q ≥ 1` quads on thirteen points are, after a permutation
of the points, the standard triangle `std q` (paper, section 0). -/
namespace EFLF3
open Finset

/-- Standard point `s` is sent to the matching actual point. -/
def build (a b c z : Fin 13) (pA pB pC : Fin 3 → Fin 13) : Fin 13 → Fin 13 :=
  ![a, b, c, pA 0, pA 1, pA 2, pB 0, pB 1, pB 2, pC 0, pC 1, pC 2, z]

theorem line_image {g : Fin 13 → Fin 13} (bij : Function.Bijective g) {j : ℕ}
    {X : Finset (Fin 13)} (sub : ∀ s ∈ longLine j, g s ∈ X) (card : X.card ≤ (longLine j).card) :
    X.image (Equiv.ofBijective g bij).symm = longLine j := by
  have eq : (longLine j).image g = X := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
      exact sub s hs
    · rw [card_image_of_injective _ bij.1]
      exact card
  rw [← eq, image_image]
  have id : (Equiv.ofBijective g bij).symm ∘ g = id := by
    funext s
    exact Equiv.ofBijective_symm_apply_apply g bij s
  rw [id, image_id]

theorem pts0 : ∀ s, s ∈ longLine 0 → s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by decide
theorem pts1 : ∀ s, s ∈ longLine 1 → s = 0 ∨ s = 2 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by decide
theorem pts2 : ∀ s, s ∈ longLine 2 → s = 1 ∨ s = 2 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by decide
theorem pts3 : ∀ s, s ∈ longLine 3 → s = 3 ∨ s = 6 ∨ s = 9 ∨ s = 12 := by decide
theorem pts4 : ∀ s, s ∈ longLine 4 → s = 4 ∨ s = 7 ∨ s = 10 ∨ s = 12 := by decide
theorem pts5 : ∀ s, s ∈ longLine 5 → s = 5 ∨ s = 8 ∨ s = 11 ∨ s = 12 := by decide
theorem cards : (longLine 0).card = 5 ∧ (longLine 1).card = 5 ∧ (longLine 2).card = 5 ∧
    (longLine 3).card = 4 ∧ (longLine 4).card = 4 ∧ (longLine 5).card = 4 := by decide

/-- A labelling of the points that is onto and respects the fives and quads gives the
permutation to the standard configuration. -/
theorem realize {A B C : Finset (Fin 13)} {K : Fin 3 → Finset (Fin 13)} {q : ℕ}
    {a b c z : Fin 13} {pA pB pC : Fin 3 → Fin 13}
    (cA : A.card = 5) (cB : B.card = 5) (cC : C.card = 5)
    (cK : ∀ i : Fin 3, i.val < q → (K i).card = 4)
    (aA : a ∈ A) (aB : a ∈ B) (bA : b ∈ A) (bC : b ∈ C) (cB' : c ∈ B) (cC' : c ∈ C)
    (pAA : ∀ i, pA i ∈ A) (pBB : ∀ i, pB i ∈ B) (pCC : ∀ i, pC i ∈ C)
    (kA : ∀ i : Fin 3, i.val < q → pA i ∈ K i) (kB : ∀ i : Fin 3, i.val < q → pB i ∈ K i)
    (kC : ∀ i : Fin 3, i.val < q → pC i ∈ K i) (kz : ∀ i : Fin 3, i.val < q → z ∈ K i)
    (onto : ∀ x, x = z ∨ x = a ∨ x = b ∨ x = c ∨ ∃ i, x = pA i ∨ x = pB i ∨ x = pC i) :
    ∃ e : Fin 13 ≃ Fin 13, A.image e = longLine 0 ∧ B.image e = longLine 1 ∧
      C.image e = longLine 2 ∧ ∀ i : Fin 3, i.val < q → (K i).image e = longLine (3 + i.val) := by
  let g := build a b c z pA pB pC
  have surj : Function.Surjective g := by
    intro x
    rcases onto x with rfl | rfl | rfl | rfl | ⟨i, h | h | h⟩
    · exact ⟨12, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    all_goals subst h; fin_cases i
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
  have bij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cards
  refine ⟨(Equiv.ofBijective g bij).symm, line_image bij ?_ (by omega), line_image bij ?_ (by omega),
    line_image bij ?_ (by omega), fun i hi => ?_⟩
  · intro s hs
    rcases pts0 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [aA, bA, pAA 0, pAA 1, pAA 2]
  · intro s hs
    rcases pts1 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [aB, cB', pBB 0, pBB 1, pBB 2]
  · intro s hs
    rcases pts2 s hs with rfl | rfl | rfl | rfl | rfl
    exacts [bC, cC', pCC 0, pCC 1, pCC 2]
  have k4 := cK i hi
  fin_cases i
  · refine line_image bij (fun s hs => ?_) (by rw [k4]; decide)
    rcases pts3 s hs with rfl | rfl | rfl | rfl
    exacts [kA 0 hi, kB 0 hi, kC 0 hi, kz 0 hi]
  · refine line_image bij (fun s hs => ?_) (by rw [k4]; decide)
    rcases pts4 s hs with rfl | rfl | rfl | rfl
    exacts [kA 1 hi, kB 1 hi, kC 1 hi, kz 1 hi]
  · refine line_image bij (fun s hs => ?_) (by rw [k4]; decide)
    rcases pts5 s hs with rfl | rfl | rfl | rfl
    exacts [kA 2 hi, kB 2 hi, kC 2 hi, kz 2 hi]

/-- List a set of three points so that the first `q` entries are prescribed distinct members. -/
theorem extend {P : Finset (Fin 13)} (three : P.card = 3) {q : ℕ} (hq : q ≤ 3) (k : Fin 3 → Fin 13)
    (hk : ∀ i : Fin 3, i.val < q → k i ∈ P)
    (inj : ∀ i j : Fin 3, i.val < q → j.val < q → k i = k j → i = j) :
    ∃ p : Fin 3 → Fin 13, (∀ i : Fin 3, i.val < q → p i = k i) ∧ (∀ i, p i ∈ P) ∧
      ∀ x ∈ P, ∃ i, p i = x := by
  have k0 : 0 < q → k 0 ∈ P := fun h => hk 0 h
  have k1 : 1 < q → k 1 ∈ P.erase (k 0) := fun h =>
    mem_erase.mpr ⟨fun e => absurd (inj 1 0 h (by simp; omega) e) (by decide), hk 1 h⟩
  have k2 : 2 < q → k 2 ∈ (P.erase (k 0)).erase (k 1) := fun h =>
    mem_erase.mpr ⟨fun e => absurd (inj 2 1 h (by simp; omega) e) (by decide),
      mem_erase.mpr ⟨fun e => absurd (inj 2 0 h (by simp; omega) e) (by decide), hk 2 h⟩⟩
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl
  · obtain ⟨x, y, w, _, _, _, rfl⟩ := card_eq_three.mp three
    refine ⟨![x, y, w], fun i h => absurd h (by omega), fun i => ?_, fun v hv => ?_⟩
    · fin_cases i <;> simp
    · rcases mem_insert.mp hv with rfl | hv
      · exact ⟨0, rfl⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact ⟨1, rfl⟩
      · exact ⟨2, (mem_singleton.mp hv).symm⟩
  · have c : (P.erase (k 0)).card = 2 := by rw [card_erase_of_mem (k0 (by omega)), three]
    obtain ⟨y, w, _, hyw⟩ := card_eq_two.mp c
    have ym : y ∈ P.erase (k 0) := hyw ▸ mem_insert_self _ _
    have wm : w ∈ P.erase (k 0) := hyw ▸ mem_insert_of_mem (mem_singleton_self _)
    refine ⟨![k 0, y, w], fun i h => ?_, fun i => ?_, fun v hv => ?_⟩
    · fin_cases i
      · rfl
      all_goals simp at h
    · fin_cases i
      exacts [k0 (by omega), mem_of_mem_erase ym, mem_of_mem_erase wm]
    · by_cases e : v = k 0
      · exact ⟨0, e.symm⟩
      have hv' : v ∈ ({y, w} : Finset (Fin 13)) := hyw ▸ mem_erase.mpr ⟨e, hv⟩
      rcases mem_insert.mp hv' with rfl | hv'
      · exact ⟨1, rfl⟩
      · exact ⟨2, (mem_singleton.mp hv').symm⟩
  · have c : ((P.erase (k 0)).erase (k 1)).card = 1 := by
      rw [card_erase_of_mem (k1 (by omega)), card_erase_of_mem (k0 (by omega)), three]
    obtain ⟨w, hw⟩ := card_eq_one.mp c
    have wm : w ∈ (P.erase (k 0)).erase (k 1) := hw ▸ mem_singleton_self _
    refine ⟨![k 0, k 1, w], fun i h => ?_, fun i => ?_, fun v hv => ?_⟩
    · fin_cases i
      · rfl
      · rfl
      · simp at h
    · fin_cases i
      exacts [k0 (by omega), mem_of_mem_erase (k1 (by omega)), mem_of_mem_erase (mem_of_mem_erase wm)]
    · by_cases e0 : v = k 0
      · exact ⟨0, e0.symm⟩
      by_cases e1 : v = k 1
      · exact ⟨1, e1.symm⟩
      have hv' : v ∈ ({w} : Finset (Fin 13)) := hw ▸ mem_erase.mpr ⟨e1, mem_erase.mpr ⟨e0, hv⟩⟩
      exact ⟨2, (mem_singleton.mp hv').symm⟩
  · have c : (((P.erase (k 0)).erase (k 1)).erase (k 2)).card = 0 := by
      rw [card_erase_of_mem (k2 (by omega)), card_erase_of_mem (k1 (by omega)),
        card_erase_of_mem (k0 (by omega)), three]
    refine ⟨k, fun _ _ => rfl, fun i => hk i (by omega), fun v hv => ?_⟩
    by_cases e0 : v = k 0
    · exact ⟨0, e0.symm⟩
    by_cases e1 : v = k 1
    · exact ⟨1, e1.symm⟩
    by_cases e2 : v = k 2
    · exact ⟨2, e2.symm⟩
    have : v ∈ ((P.erase (k 0)).erase (k 1)).erase (k 2) :=
      mem_erase.mpr ⟨e2, mem_erase.mpr ⟨e1, mem_erase.mpr ⟨e0, hv⟩⟩⟩
    rw [card_eq_zero.mp c] at this
    exact absurd this (notMem_empty v)

/-- List a family of one to three lines. -/
theorem enum {P : Finset (Finset (Fin 13))} {q : ℕ} (hc : P.card = q) (hq : 1 ≤ q ∧ q ≤ 3) :
    ∃ K : Fin 3 → Finset (Fin 13), (∀ i : Fin 3, i.val < q → K i ∈ P) ∧
      (∀ i j : Fin 3, i.val < q → j.val < q → K i = K j → i = j) ∧
      ∀ L ∈ P, ∃ i : Fin 3, i.val < q ∧ K i = L := by
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl
  · obtain ⟨A, rfl⟩ := card_eq_one.mp hc
    refine ⟨fun _ => A, fun _ _ => mem_singleton_self A, fun i j hi hj _ => ?_, fun L hl => ?_⟩
    · exact Fin.ext (by omega)
    · exact ⟨0, by decide, (mem_singleton.mp hl).symm⟩
  · obtain ⟨A, B, ne, rfl⟩ := card_eq_two.mp hc
    refine ⟨![A, B, B], fun i hi => ?_, fun i j hi hj e => ?_, fun L hl => ?_⟩
    · fin_cases i <;> simp at hi ⊢
    · fin_cases i <;> fin_cases j <;> simp at hi hj e ⊢ <;> simp_all
    · rcases mem_insert.mp hl with rfl | hl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, (mem_singleton.mp hl).symm⟩
  · obtain ⟨A, B, C, ab, ac, bc, rfl⟩ := card_eq_three.mp hc
    refine ⟨![A, B, C], fun i _ => ?_, fun i j _ _ e => ?_, fun L hl => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> simp_all
    · rcases mem_insert.mp hl with rfl | hl
      · exact ⟨0, by decide, rfl⟩
      rcases mem_insert.mp hl with rfl | hl
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, (mem_singleton.mp hl).symm⟩

section Geometry
variable {A B C : Finset (Fin 13)}

/-- Three fives pairwise meeting at most once, with a point outside their union, form a
triangle: they pairwise meet exactly once, have no common point, and cover twelve points. -/
theorem triangle (cA : A.card = 5) (cB : B.card = 5) (cC : C.card = 5)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (bc : (B ∩ C).card ≤ 1)
    {z : Fin 13} (hz : z ∉ A ∪ B ∪ C) :
    (A ∩ B).card = 1 ∧ (A ∩ C).card = 1 ∧ (B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 12 ∧
      ∀ x, x ∈ A → x ∈ B → x ∈ C → False := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at h2
  have h4 := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h5 : (A ∪ B ∪ C).card ≤ 12 := by
    have := card_le_card (show A ∪ B ∪ C ⊆ univ.erase z from fun x hx =>
      mem_erase.mpr ⟨fun e => hz (e ▸ hx), mem_univ x⟩)
    rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin] at this
    exact this
  have h0 : ((A ∩ C) ∩ (B ∩ C)).card = 0 := by omega
  refine ⟨by omega, by omega, by omega, by omega, fun x xa xb xc => ?_⟩
  have : x ∈ (A ∩ C) ∩ (B ∩ C) := by simp [xa, xb, xc]
  rw [card_eq_zero.mp h0] at this
  exact notMem_empty x this

/-- A quad meeting each five at most once contains the outer point and meets each five once. -/
theorem quad_shape {K : Finset (Fin 13)} (cK : K.card = 4) (ka : (K ∩ A).card ≤ 1)
    (kb : (K ∩ B).card ≤ 1) (kc : (K ∩ C).card ≤ 1) {z : Fin 13}
    (out : ∀ x, x ∉ A ∪ B ∪ C → x = z) :
    z ∈ K ∧ (K ∩ A).card = 1 ∧ (K ∩ B).card = 1 ∧ (K ∩ C).card = 1 := by
  have sub : K ⊆ insert z ((K ∩ A) ∪ (K ∩ B) ∪ (K ∩ C)) := by
    intro x hx
    by_cases h : x ∈ A ∪ B ∪ C
    · apply mem_insert_of_mem
      simp only [mem_union, mem_inter] at h ⊢
      tauto
    · exact (out x h) ▸ mem_insert_self _ _
  have u1 := card_union_le ((K ∩ A) ∪ (K ∩ B)) (K ∩ C)
  have u2 := card_union_le (K ∩ A) (K ∩ B)
  have c1 := (card_le_card sub).trans (card_insert_le _ _)
  have zk : z ∈ K := by
    by_contra hz
    have sub' : K ⊆ (K ∩ A) ∪ (K ∩ B) ∪ (K ∩ C) := by
      intro x hx
      have := sub hx
      rcases mem_insert.mp this with rfl | h
      · exact absurd hx hz
      · exact h
    have := card_le_card sub'
    omega
  exact ⟨zk, by omega, by omega, by omega⟩

/-- The three points of a quad on the fives are distinct private points. -/
theorem quad_private {K : Finset (Fin 13)} (cK : K.card = 4) {z p r s : Fin 13}
    (out : ∀ x, x ∉ A ∪ B ∪ C → x = z)
    (hp : K ∩ A = {p}) (hr : K ∩ B = {r}) (hs : K ∩ C = {s}) :
    p ∉ B ∧ p ∉ C ∧ r ∉ A ∧ r ∉ C ∧ s ∉ A ∧ s ∉ B := by
  have sub : K ⊆ {z, p, r, s} := by
    intro x hx
    by_cases h : x ∈ A ∪ B ∪ C
    · simp only [mem_union] at h
      rcases h with (h | h) | h
      · have : x ∈ K ∩ A := mem_inter.mpr ⟨hx, h⟩
        rw [hp, mem_singleton] at this
        simp [this]
      · have : x ∈ K ∩ B := mem_inter.mpr ⟨hx, h⟩
        rw [hr, mem_singleton] at this
        simp [this]
      · have : x ∈ K ∩ C := mem_inter.mpr ⟨hx, h⟩
        rw [hs, mem_singleton] at this
        simp [this]
    · simp [out x h]
  have pK : p ∈ K := (mem_inter.mp (hp ▸ mem_singleton_self p)).1
  have rK : r ∈ K := (mem_inter.mp (hr ▸ mem_singleton_self r)).1
  have sK : s ∈ K := (mem_inter.mp (hs ▸ mem_singleton_self s)).1
  have small : ∀ x y : Fin 13, ({z, p, r, s} : Finset (Fin 13)) ⊆ {z, x, y} → False := by
    intro x y h
    have := (card_le_card (sub.trans h)).trans card_le_three
    omega
  have pr : p ≠ r := fun e => small p s (by intro v; simp only [e, mem_insert, mem_singleton]; tauto)
  have ps : p ≠ s := fun e => small p r (by intro v; simp only [e, mem_insert, mem_singleton]; tauto)
  have rs : r ≠ s := fun e => small p r (by intro v; simp only [e, mem_insert, mem_singleton]; tauto)
  have nb : ∀ {x : Fin 13} {X : Finset (Fin 13)} {y : Fin 13}, x ∈ K → K ∩ X = {y} → x ≠ y → x ∉ X :=
    fun xk h ne xX => ne (mem_singleton.mp (h ▸ mem_inter.mpr ⟨xk, xX⟩))
  exact ⟨nb pK hr pr, nb pK hs ps, nb rK hp pr.symm, nb rK hs rs, nb sK hp ps.symm, nb sK hr rs.symm⟩

end Geometry

end EFLF3

