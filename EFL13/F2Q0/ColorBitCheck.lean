module
public import EFL13.F2Q0.ColorFastCheck
@[expose] public section

/-! Bitset-boomcontrole (Claude, 10 december 2026).

Kandidaten `cs` (de wortellijst), indices `j < cs.length`. De actieve verzameling is een bitset `A` over
indices. Twee tabellen als getallen met velden van `W` bits: rij `i` van `K` = indices die pivot `i` behoudt,
rij `i` van `C` = indices die `i` in precies één punt snijden (conservatief: maskers ≥ 2^13 altijd).
De juistheid van beide tabellen is één beslisbare eis `tabOK`. Bladen: klassen als lijsten indices. -/

namespace EFLBitCheck
open EFLTree EFLMask Finset EFLTwoFivesTwoQuads EFLFastCheck

/-- Rij `i` van een tabel met velden van `W` bits. -/
def row (W T i : Nat) : Nat := (T >>> (W * i)) % 2 ^ W

/-- Behoudcriterium (gelijk aan `EFLFastCheck.fkeep`). -/
def keepCrit (p a : Nat) : Bool :=
  p == a || ((p &&& a) &&& ((p &&& a) - 1) == 0) || decide (8192 ≤ a)

/-- Conflictcriterium: precies één gemeenschappelijk bit, of een te groot masker. -/
def confCrit (a b : Nat) : Bool :=
  (a &&& b != 0 && ((a &&& b) &&& ((a &&& b) - 1) == 0)) || decide (8192 ≤ a) || decide (8192 ≤ b)

theorem confCrit_comm (a b : Nat) : confCrit a b = confCrit b a := by
  unfold confCrit
  rw [Nat.and_comm a b]
  cases decide (8192 ≤ a) <;> cases decide (8192 ≤ b) <;> simp

def tabOK (cs : List Nat) (W K C : Nat) : Bool :=
  (List.range cs.length).all fun i => (List.range cs.length).all fun j =>
    ((row W K i).testBit j == keepCrit (cs.getD i 0) (cs.getD j 0)) &&
    ((row W C i).testBit j == confCrit (cs.getD i 0) (cs.getD j 0))

theorem tab_keep {cs W K C} (h : tabOK cs W K C = true) {i j : Nat} (hi : i < cs.length)
    (hj : j < cs.length) : (row W K i).testBit j = keepCrit (cs.getD i 0) (cs.getD j 0) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem tab_conf {cs W K C} (h : tabOK cs W K C = true) {i j : Nat} (hi : i < cs.length)
    (hj : j < cs.length) : (row W C i).testBit j = confCrit (cs.getD i 0) (cs.getD j 0) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

/-- Twee lijnen van een lineaire familie behouden elkaar. -/
theorem keep_of_linear {F : Nat → Prop} (lin : EFLTree.Linear 13 F) {p a : Nat}
    (hp : F p) (ha : F a) : keepCrit p a = true := by
  by_cases eq : p = a
  · simp [keepCrit, eq]
  · unfold keepCrit
    by_contra bad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at bad
    obtain ⟨⟨_, two⟩, small⟩ := bad
    have ov := two_of_bits (x := a) small (by rw [Nat.and_comm a p]; exact two)
    rw [overlap_comm] at ov
    have := lin _ _ hp ha eq
    omega

/-- Geen conflict volgens het criterium: twee verschillende lijnen snijden niet. -/
theorem no_meet_of_conf {F : Nat → Prop} (lin : EFLTree.Linear 13 F) {a b : Nat}
    (fa : F a) (fb : F b) (ne : a ≠ b) (h : confCrit a b = false) : overlap 13 a b = 0 := by
  unfold confCrit at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, not_le] at h
  obtain ⟨⟨hz | hz, ha⟩, _⟩ := h
  · exact overlap_zero hz
  · have two := two_of_bits ha (by simpa using hz)
    have := lin a b fa fb ne
    omega

/-- Controle van één klasse (indices). -/
def chkCls (n W C : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | j :: js, acc => decide (j < n) && (row W C j &&& acc == 0) && chkCls n W C js (acc ||| 2 ^ j)

theorem chkCls_spec (n W C : Nat) : ∀ (g : List Nat) (acc : Nat), chkCls n W C g acc = true →
    (∀ k ∈ g, k < n) ∧ (∀ l ∈ g, ∀ k, acc.testBit k = true → (row W C l).testBit k = false) ∧
    g.Pairwise (fun k l => (row W C l).testBit k = false) := by
  intro g
  induction g with
  | nil => intro _ _; simp
  | cons j js ih =>
    intro acc h
    simp only [chkCls, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hj, hz⟩, hr⟩ := h
    obtain ⟨lt, before, pw⟩ := ih _ hr
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hj
      · exact lt k hk
    · intro l hl k hk
      rcases List.mem_cons.mp hl with rfl | hl
      · have := testBit_land_false (t := k) hz
        simp only [hk, Bool.and_true] at this
        exact this
      · exact before l hl k (by simp [Nat.testBit_or, hk])
    · refine List.pairwise_cons.mpr ⟨fun l hl => before l hl j ?_, pw⟩
      simp [Nat.testBit_or]

def leafOK (cs : List Nat) (W C A : Nat) (classes : List (List Nat)) : Bool :=
  decide (classes.length ≤ 13) && classes.all (fun g => chkCls cs.length W C g 0) &&
    (A &&& coverAll classes == A)

/-- Invariant: elke lijn van `F` heeft een actieve index. -/
def Inv (F : Nat → Prop) (cs : List Nat) (A : Nat) : Prop :=
  ∀ a, F a → ∃ j, j < cs.length ∧ cs.getD j 0 = a ∧ A.testBit j = true

theorem leaf_sound {F : Nat → Prop} (lin : EFLTree.Linear 13 F) {cs W K C A}
    (tab : tabOK cs W K C = true) (inv : Inv F cs A) {classes : List (List Nat)}
    (h : leafOK cs W C A classes = true) : Colourable 13 13 F := by
  classical
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨bound, hc⟩, hcov⟩ := h
  have ex (a : Nat) (fa : F a) :
      ∃ i : Fin classes.length, ∃ j ∈ classes[i], j < cs.length ∧ cs.getD j 0 = a := by
    obtain ⟨j, hj, eq, act⟩ := inv a fa
    have cov : (coverAll classes).testBit j = true := by
      have := congrArg (fun z => z.testBit j) hcov
      simp only [Nat.testBit_and, act, Bool.true_and] at this
      exact this
    obtain ⟨g, hg, jg⟩ := mem_of_coverAll classes j cov
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨i, hi⟩, j, e.symm ▸ jg, hj, eq⟩
  let c (a : Nat) : Fin 13 :=
    if h : F a then ⟨(ex a h).choose.val, (ex a h).choose.isLt.trans_le bound⟩ else 0
  refine ⟨c, ?_⟩
  intro a b fa fb ne pos same
  have idx : (ex a fa).choose = (ex b fb).choose := by
    apply Fin.ext
    simpa [c, fa, fb] using congrArg Fin.val same
  obtain ⟨ja, mja, _, ea⟩ := (ex a fa).choose_spec
  obtain ⟨jb, mjb, _, eb⟩ := (ex b fb).choose_spec
  rw [← idx] at mjb
  set g := classes[(ex a fa).choose]
  have gok := List.all_eq_true.mp hc g (List.getElem_mem _)
  obtain ⟨lt, _, pw⟩ := chkCls_spec _ _ _ g 0 gok
  have pw' : g.Pairwise (fun k l => confCrit (cs.getD k 0) (cs.getD l 0) = false) := by
    apply List.Pairwise.imp_of_mem _ pw
    intro k l hk hl r
    rw [tab_conf tab (lt l hl) (lt k hk), confCrit_comm] at r
    exact r
  have symm : Std.Symm (fun k l : Nat => confCrit (cs.getD k 0) (cs.getD l 0) = false) :=
    ⟨fun k l hkl => by rw [confCrit_comm]; exact hkl⟩
  have nej : ja ≠ jb := fun e => ne (by rw [← ea, ← eb, e])
  have r := List.Pairwise.forall pw' mja mjb nej
  rw [ea, eb] at r
  rw [no_meet_of_conf lin fa fb ne r] at pos
  exact Nat.lt_irrefl 0 pos

/-- Verwijder index `i` uit bitset `A` (één keer `A` in de term, zodat ketens lineair blijven). -/
def drop (A i : Nat) : Nat := A ^^^ (A &&& 2 ^ i)

def accepted (cs : List Nat) (W K C : Nat) : Nat → Tree → Bool
  | A, .leaf classes => leafOK cs W C A classes
  | A, .split i yes no =>
      decide (i < cs.length) && accepted cs W K C (A &&& row W K i) yes &&
        accepted cs W K C (drop A i) no

theorem accepted_sound {F : Nat → Prop} (lin : EFLTree.Linear 13 F) {cs W K C}
    (tab : tabOK cs W K C = true) (t : Tree) :
    ∀ A, Inv F cs A → accepted cs W K C A t = true → Colourable 13 13 F := by
  induction t with
  | leaf classes =>
    intro A inv ok
    exact leaf_sound lin tab inv ok
  | split i yes no iy ineg =>
    intro A inv ok
    simp only [accepted, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hi, hy⟩, hn⟩ := ok
    by_cases h : F (cs.getD i 0)
    · refine iy _ ?_ hy
      intro a fa
      obtain ⟨j, hj, eq, act⟩ := inv a fa
      refine ⟨j, hj, eq, ?_⟩
      rw [Nat.testBit_and, act, tab_keep tab hi hj, eq, keep_of_linear lin h fa]
      rfl
    · apply ineg _ ?_ hn
      intro a fa
      obtain ⟨j, hj, eq, act⟩ := inv a fa
      refine ⟨j, hj, eq, ?_⟩
      have nij : i ≠ j := fun e => h (by rw [e, eq]; exact fa)
      simp [drop, Nat.testBit_xor, Nat.testBit_and, act, nij]

theorem colours_of_core {Q : Finset (Finset (Fin 13))} {core : Core} {cs : List Nat}
    {W K C : Nat} {tree : Tree}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (shape : (Q.filter (4 ≤ ·.card)).image mask = core.toFinset)
    (hcs : rootActive core = cs) (tab : tabOK cs W K C = true)
    (checked : accepted cs W K C (2 ^ cs.length - 1) tree = true) :
    ∃ c : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → c L ≠ c M := by
  suffices hh : Colourable 13 13 (encoded Q) by
    obtain ⟨c,hc⟩ := subtype_pullback hh
    exact ⟨c,fun a b ne ⟨x,xa,xb⟩ => hc a b ne ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩⟩
  apply accepted_sound (encoded_linear linear) tab tree _ ?_ checked
  intro a ha
  have mem : a ∈ cs := by
    rw [← hcs]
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
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp mem
  refine ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hj, e], ?_⟩
  rw [Nat.testBit_two_pow_sub_one]
  simpa using hj

end EFLBitCheck

namespace EFLF2Q0
open EFLTree EFLBitCheck

theorem inv_full {F : Nat → Prop} {active : List Nat}
    (cover : ∀ a, F a → a ∈ active) : Inv F active (2 ^ active.length - 1) := by
  intro a ha
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp (cover a ha)
  refine ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hj, e], ?_⟩
  rw [Nat.testBit_two_pow_sub_one]
  simpa using hj

theorem colorBitSplit {F : Nat → Prop} (lin : Linear 13 F) {cs W K C A}
    (tab : tabOK cs W K C = true) (i : Nat) (hi : i < cs.length) (inv : Inv F cs A)
    (yes : Inv F cs (A &&& row W K i) → Colourable 13 13 F)
    (no : Inv F cs (drop A i) → Colourable 13 13 F) : Colourable 13 13 F := by
  by_cases h : F (cs.getD i 0)
  · apply yes
    intro a fa
    obtain ⟨j, hj, eq, act⟩ := inv a fa
    refine ⟨j, hj, eq, ?_⟩
    rw [Nat.testBit_and, act, tab_keep tab hi hj, eq, keep_of_linear lin h fa]
    rfl
  · apply no
    intro a fa
    obtain ⟨j, hj, eq, act⟩ := inv a fa
    refine ⟨j, hj, eq, ?_⟩
    have nij : i ≠ j := fun e => h (by rw [e, eq]; exact fa)
    simp [drop, Nat.testBit_xor, Nat.testBit_and, act, nij]

end EFLF2Q0
