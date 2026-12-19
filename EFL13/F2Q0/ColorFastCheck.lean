module
public import EFL13.F2Q0.ColorPacked
@[expose] public section

/-! Snelle boomcontrole (Claude, 9 december 2026), derde versie.

Bomen zijn de `Tree`s van `EFLTwoFivesTwoQuads` (bladen = kleurklassen als lijsten maskers), opgeslagen als één
getal en gedecodeerd met `EFLPacked.decode`. De bladcontrole `leafOK` is goedkoop in de kernel:
* per klasse een accumulator; alleen als een lijn de eerdere lijnen van haar klasse raakt, volgt een toets
  tegen die (weinige) eerdere lijnen: disjunct of minstens twee gemeenschappelijke punten;
* dekking via één bitset over alle maskers: per actieve lijn één `testBit`.
De splitsingen gebruiken `fkeep`, een bittest die minstens alles behoudt wat in een lineaire familie past. -/

namespace EFLFastCheck
open EFLTree EFLMask Finset EFLTwoFivesTwoQuads

/-- Aantal gezette bits onder 13. -/
def cnt (z : Nat) : Nat := ((List.range 13).filter z.testBit).length

/-- Eigenschap van één masker: twee of meer gezette bits (bittest) geeft telling minstens twee. -/
def TwoBits (z : Nat) : Prop := z &&& (z - 1) ≠ 0 → 2 ≤ cnt z

instance (z : Nat) : Decidable (TwoBits z) := by unfold TwoBits; infer_instance

theorem twoBits_of_bound (z n : Nat) (hz : z < 2 ^ n) (h : z &&& (z - 1) ≠ 0) :
    2 ≤ ((List.range n).filter z.testBit).length := by
  have mem (i : Nat) : i ∈ (List.range n).filter z.testBit ↔ z.testBit i = true := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨And.right, fun hit => ⟨?_,hit⟩⟩
    apply Nat.lt_of_not_ge
    intro ge
    have hi := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) ge))
    rw [hi] at hit
    contradiction
  cases e : (List.range n).filter z.testBit with
  | nil =>
    have zero : z = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have empty := mem i
      simp [e] at empty
      simpa using empty
    subst z
    exact False.elim (h rfl)
  | cons a t =>
    cases t with
    | nil =>
      have one : z = 2 ^ a := by
        apply Nat.eq_of_testBit_eq
        intro i
        have only := mem i
        rw [e, List.mem_singleton] at only
        rw [Nat.testBit_two_pow]
        by_cases he : a = i
        · rw [decide_eq_true he]
          exact only.mp he.symm
        · rw [decide_eq_false he]
          cases hbit : z.testBit i with
          | false => rfl
          | true => exact False.elim (he (only.mpr hbit).symm)
      rw [one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self] at h
      contradiction
    | cons b l => simp

theorem chunk (k : Nat) (hk : k < 16) : ∀ z, z < 512 → TwoBits (512 * k + z) := by
  intro z hz h
  exact twoBits_of_bound _ 13 (by omega) h


theorem cnt_two (z : Nat) (hz : z < 8192) : TwoBits z := by
  have e : z = 512 * (z / 512) + z % 512 := (Nat.div_add_mod z 512).symm
  rw [e]
  exact chunk (z / 512) (by omega) (z % 512) (Nat.mod_lt _ (by decide))

theorem testBit_land_false {x y t : Nat} (h : x &&& y = 0) :
    (x.testBit t && y.testBit t) = false := by
  have := congrArg (fun z => z.testBit t) h
  simpa [Nat.testBit_and] using this

theorem overlap_comm (a b : Nat) : overlap 13 a b = overlap 13 b a := by
  unfold overlap
  congr 1
  apply List.filter_congr
  intro i _
  exact Bool.and_comm _ _

theorem overlap_eq_cnt (x y : Nat) : overlap 13 x y = cnt (x &&& y) := by
  unfold overlap cnt
  congr 1
  apply List.filter_congr
  intro i _
  simp [Nat.testBit_and]

theorem two_of_bits {x y : Nat} (hx : x < 8192) (h : (x &&& y) &&& ((x &&& y) - 1) ≠ 0) :
    2 ≤ overlap 13 x y := by
  rw [overlap_eq_cnt]
  exact cnt_two _ (lt_of_le_of_lt Nat.and_le_left hx) h

theorem overlap_zero {a b : Nat} (h : a &&& b = 0) : overlap 13 a b = 0 := by
  unfold overlap
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro i _
  simpa using testBit_land_false (t := i) h

/-- Mogen `a` en `b` dezelfde kleur hebben? Disjunct, of minstens twee gemeenschappelijke punten. -/
def compat (a b : Nat) : Bool :=
  a &&& b == 0 || ((a &&& b) &&& ((a &&& b) - 1) != 0 && decide (a < 8192) && decide (b < 8192))

theorem compat_comm (a b : Nat) : compat a b = compat b a := by
  unfold compat
  rw [Nat.and_comm a b]
  cases decide (a < 8192) <;> cases decide (b < 8192) <;> simp

/-- Twee verschillende lijnen van een lineaire familie die `compat` zijn, snijden elkaar niet. -/
theorem compat_no_meet {F : Nat → Prop} (lin : EFLTree.Linear 13 F) {a b : Nat}
    (fa : F a) (fb : F b) (ne : a ≠ b) (h : compat a b = true) : overlap 13 a b = 0 := by
  unfold compat at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  rcases h with dis | ⟨⟨two, ha⟩, _⟩
  · exact overlap_zero dis
  · have := two_of_bits ha two
    have := lin a b fa fb ne
    omega

/-- Controle van één kleurklasse. -/
def chkClass : List Nat → Nat → List Nat → Bool
  | [], _, _ => true
  | a :: as, acc, prev =>
    (acc &&& a == 0 || prev.all (fun q => compat q a)) && chkClass as (acc ||| a) (a :: prev)

theorem chkClass_spec : ∀ (g : List Nat) (acc : Nat) (prev : List Nat),
    (∀ q ∈ prev, ∀ t, q.testBit t = true → acc.testBit t = true) →
    chkClass g acc prev = true →
    (∀ a ∈ g, ∀ q ∈ prev, compat q a = true) ∧ g.Pairwise (fun a b => compat a b = true) := by
  intro g
  induction g with
  | nil => intro _ _ _ _; simp
  | cons a as ih =>
    intro acc prev inv h
    simp only [chkClass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hz, hr⟩ := h
    have inv' : ∀ q ∈ a :: prev, ∀ t, q.testBit t = true → (acc ||| a).testBit t = true := by
      intro q hq t ht
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [Nat.testBit_or, ht]
      · simp [Nat.testBit_or, inv q hq t ht]
    obtain ⟨before, pw⟩ := ih _ _ inv' hr
    have head : ∀ q ∈ prev, compat q a = true := by
      intro q hq
      rcases hz with hz | hz
      · unfold compat
        apply Bool.or_eq_true_iff.mpr
        left
        apply beq_iff_eq.mpr
        apply Nat.eq_of_testBit_eq
        intro t
        simp only [Nat.testBit_and, Nat.zero_testBit]
        cases hq1 : q.testBit t
        · simp
        · have := testBit_land_false (t := t) hz
          simp only [inv q hq t hq1, Bool.true_and] at this
          simp [this]
      · exact List.all_eq_true.mp hz q hq
    refine ⟨?_, ?_⟩
    · intro b hb q hq
      rcases List.mem_cons.mp hb with rfl | hb
      · exact head q hq
      · exact before b hb q (List.mem_cons_of_mem _ hq)
    · exact List.pairwise_cons.mpr ⟨fun b hb => before b hb a (by simp), pw⟩

/-- Bitset van een lijst maskers. -/
def bits : List Nat → Nat
  | [] => 0
  | m :: ms => 2 ^ m ||| bits ms

def coverAll : List (List Nat) → Nat
  | [] => 0
  | g :: gs => bits g ||| coverAll gs

theorem mem_of_bits : ∀ (ms : List Nat) (a : Nat), (bits ms).testBit a = true → a ∈ ms := by
  intro ms
  induction ms with
  | nil => intro a h; simp [bits] at h
  | cons m ms ih =>
    intro a h
    simp only [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_two_pow] at h
      exact List.mem_cons.mpr (Or.inl (of_decide_eq_true h).symm)
    · exact List.mem_cons_of_mem _ (ih a h)

theorem mem_of_coverAll : ∀ (gs : List (List Nat)) (a : Nat), (coverAll gs).testBit a = true →
    ∃ g ∈ gs, a ∈ g := by
  intro gs
  induction gs with
  | nil => intro a h; simp [coverAll] at h
  | cons g gs ih =>
    intro a h
    simp only [coverAll, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨g, by simp, mem_of_bits g a h⟩
    · obtain ⟨g', hg', ha⟩ := ih a h
      exact ⟨g', List.mem_cons_of_mem _ hg', ha⟩

/-- Snelle bladcontrole. -/
def leafOK (active : List Nat) (classes : List (List Nat)) : Bool :=
  decide (classes.length ≤ 13) && classes.all (fun g => chkClass g 0 []) &&
    (let B := coverAll classes; active.all (fun a => B.testBit a))

theorem leaf_sound {F : Nat → Prop} (lin : EFLTree.Linear 13 F)
    {active : List Nat} (cover : ∀ a, F a → a ∈ active)
    {classes : List (List Nat)} (h : leafOK active classes = true) : Colourable 13 13 F := by
  classical
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, hc⟩, hcov⟩ := h
  have ex (a : Nat) (fa : F a) : ∃ i : Fin classes.length, a ∈ classes[i] := by
    obtain ⟨g, hg, ha⟩ := mem_of_coverAll classes a (List.all_eq_true.mp hcov a (cover a fa))
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨i, hi⟩, eq.symm ▸ ha⟩
  let c (a : Nat) : Fin 13 :=
    if h : F a then ⟨(ex a h).choose.val, (ex a h).choose.isLt.trans_le bound⟩ else 0
  refine ⟨c, ?_⟩
  intro a b fa fb ne pos same
  have idx : (ex a fa).choose = (ex b fb).choose := by
    apply Fin.ext
    simpa [c, fa, fb] using congrArg Fin.val same
  have ac := (ex a fa).choose_spec
  have bc := (ex b fb).choose_spec
  rw [← idx] at bc
  have gok := List.all_eq_true.mp hc _ (List.getElem_mem (ex a fa).choose.isLt)
  obtain ⟨_, pw⟩ := chkClass_spec _ 0 [] (by simp) gok
  have symm : Std.Symm (fun a b : Nat => compat a b = true) :=
    ⟨fun x y hxy => by rw [compat_comm]; exact hxy⟩
  have ok := List.Pairwise.forall pw ac bc ne
  rw [compat_no_meet lin fa fb ne ok] at pos
  exact Nat.lt_irrefl 0 pos

/-- Behoudt minstens alles wat met `x` in een lineaire familie kan zitten. -/
def fkeep (x y : Nat) : Bool :=
  x == y || ((x &&& y) &&& ((x &&& y) - 1) == 0) || decide (8192 ≤ y)

def accepted (active : List Nat) : Tree → Bool
  | .leaf classes => leafOK active classes
  | .split pivot yes no =>
      accepted (active.filter (fkeep pivot)) yes &&
      accepted (active.filter (fun m => m != pivot)) no

theorem accepted_sound {F : Nat → Prop} (lin : EFLTree.Linear 13 F) (t : Tree) :
    ∀ active, (∀ a, F a → a ∈ active) → accepted active t = true → Colourable 13 13 F := by
  induction t with
  | leaf classes =>
    intro active cover ok
    exact leaf_sound lin cover ok
  | split pivot yes no iy ineg =>
    intro active cover ok
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : F pivot
    · refine iy _ ?_ hy
      intro a ha
      apply List.mem_filter.mpr
      refine ⟨cover a ha, ?_⟩
      by_cases eq : pivot = a
      · simp [fkeep, eq]
      · unfold fkeep
        by_contra bad
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at bad
        obtain ⟨⟨_, two⟩, small⟩ := bad
        have ov := two_of_bits (x := a) small (by rw [Nat.and_comm a pivot]; exact two)
        rw [overlap_comm] at ov
        have := lin _ _ h ha eq
        omega
    · apply ineg _ ?_ hn
      intro a ha
      exact List.mem_filter.mpr ⟨cover a ha, by simp [show a ≠ pivot from fun eq => h (eq ▸ ha)]⟩

/-! Kort-maskerlemma, overgenomen uit `EFL13.TwoFivesTwoQuads.Kernel` (daar privé). -/

private theorem sum2_short {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    EFLTree.Short n (2^i + 2^j) := by
  apply Or.inl
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,j,h,hj,rfl⟩
  · exact ⟨j,i,h,hi,add_comm ..⟩

private theorem sum3_short {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : EFLTree.Short n (2^i + 2^j + 2^k) := by
  apply Or.inr
  by_cases a : i < j <;> by_cases b : j < k <;> by_cases c : i < k <;>
    first
    | exact ⟨i,j,k,by omega,by omega,hk,rfl⟩
    | exact ⟨i,k,j,by omega,by omega,hj,by omega⟩
    | exact ⟨j,i,k,by omega,by omega,hk,by omega⟩
    | exact ⟨j,k,i,by omega,by omega,hi,by omega⟩
    | exact ⟨k,i,j,by omega,by omega,hj,by omega⟩
    | exact ⟨k,j,i,by omega,by omega,hi,by omega⟩

theorem short_of_card {n : ℕ} (a : Finset (Fin n)) (hc : a.card = 2 ∨ a.card = 3) :
    EFLTree.Short n (mask a) := by
  rcases hc with h | h
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    simpa [mask, hij] using sum2_short i.isLt j.isLt (fun e => hij (Fin.ext e))
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp h
    simpa [mask, hij, hik, hjk, add_assoc] using
      sum3_short i.isLt j.isLt k.isLt (fun e => hij (Fin.ext e))
        (fun e => hik (Fin.ext e)) (fun e => hjk (Fin.ext e))

/-- Zelfde conclusie als `EFLTwoFivesTwoQuads.colours_of_core`, met de snelle controle. -/
theorem colours_of_core {Q : Finset (Finset (Fin 13))} {core : Core} {tree : Tree}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (shape : (Q.filter (4 ≤ ·.card)).image mask = core.toFinset)
    (checked : accepted (rootActive core) tree = true) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  suffices hh : Colourable 13 13 (encoded Q) by
    obtain ⟨c,hc⟩ := subtype_pullback hh
    exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩⟩
  apply accepted_sound (encoded_linear linear) tree (rootActive core) ?_ checked
  intro a ha
  have required : ∀ b ∈ core, encoded Q b := by
    intro b hb
    obtain ⟨B,hB,eq⟩ := mem_image.mp (shape.symm ▸ List.mem_toFinset.mpr hb)
    exact ⟨B,(mem_filter.mp hB).1,eq⟩
  apply mem_restrictBy (encoded_linear linear) required ha
  obtain ⟨L,hL,rfl⟩ := ha
  by_cases long : 4 ≤ L.card
  · exact List.mem_append_left _ (List.mem_toFinset.mp (shape ▸
      mem_image_of_mem mask (mem_filter.mpr ⟨hL,long⟩)))
  · have := size L hL
    exact List.mem_append_right _ (mem_shortMasks (short_of_card L (by omega)))

end EFLFastCheck
