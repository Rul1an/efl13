module
public import EFL13.R6.R20C7
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

/-!
# c7 ∩ buitenruimte 20 zonder enumeratiehypothese

Claude Opus 5.5, 6 december 2026. Privé.

Bewijst `enum20 : EnumHyp S20 C7 reps20` structureel:

1. **Koppeling** (`o_le`, `r_le`, `covered_of_covF`, `disj_of_space`, `copy_pair`, `K_le`):
   de censusgrootheden van `fam (dF f)` worden begrensd door tellingen op de klassentoewijzing `f`.
2. **Verkleining** (`forced_out`): uit twee kopiepunten en K ≥ 3 volgt dat alle elf buitenlijnen
   door de punten 0 en 1 onverankerd (Out) zijn.
3. **Classificatie** (`classify`): dan zijn {12, 48} en {20, 40} twee verschillende klassen; 88
   en 100 zijn Out of hebben een eigen anker.
4. **Hernummering** (`relabel`, `perm_ext`): dat is op ankerhernummering na een van de vier
   representanten.

Daarmee is `r20c7_closed` de stelling voor c7 ∩ ruimte 20 zonder open hypothese.
-/

namespace EFL13R6Brug
open Finset LL

/-! ## Feiten over ruimte 20 (kernel) -/

theorem S20_nodup : S20.Nodup := by decide

theorem S20_lt : ∀ m ∈ S20, m < 128 := by decide

theorem S20_sep : ∀ m ∈ S20, ∀ m' ∈ S20, m ≠ m' → ∃ y < 7, m.testBit y ≠ m'.testBit y := by
  decide

theorem S20_meet : ∀ m ∈ S20, ∀ m' ∈ S20, m &&& m' ≠ 0 →
    ∃ y < 7, m.testBit y = true ∧ m'.testBit y = true := by decide

def Dg (p : Nat) : Nat := (S20.filter (fun m => m.testBit p)).length

theorem Dg_vals : Dg 0 = 6 ∧ Dg 1 = 6 ∧ Dg 2 = 5 ∧ Dg 3 = 5 ∧ Dg 4 = 5 ∧ Dg 5 = 5 ∧ Dg 6 = 4 := by
  decide

theorem Dg_big : ∀ p < 7, 6 ≤ Dg p → p = 0 ∨ p = 1 := by decide

theorem Dg_le : ∀ p < 7, Dg p ≤ 6 := by decide

/-- Een disjunct drietal mijdt nooit twee verschillende punten. -/
theorem F3 : ∀ m1 ∈ S20, ∀ m2 ∈ S20, ∀ m3 ∈ S20, m1 ≠ m2 → m1 ≠ m3 → m2 ≠ m3 →
    m1 &&& m2 = 0 → m1 &&& m3 = 0 → m2 &&& m3 = 0 → ∀ p : Fin 7, ∀ q : Fin 7, p ≠ q →
    (m1.testBit p.val = true ∨ m2.testBit p.val = true ∨ m3.testBit p.val = true ∨
      m1.testBit q.val = true ∨ m2.testBit q.val = true ∨ m3.testBit q.val = true) := by
  decide +kernel

/-- Er zijn geen vier paarsgewijs disjuncte lijnen. -/
theorem F4 : ∀ m1 ∈ S20, ∀ m2 ∈ S20, ∀ m3 ∈ S20, m1 ≠ m2 → m1 ≠ m3 → m2 ≠ m3 →
    m1 &&& m2 = 0 → m1 &&& m3 = 0 → m2 &&& m3 = 0 → ∀ m4 ∈ S20,
    m4 ≠ m1 → m4 ≠ m2 → m4 ≠ m3 →
    (m4 &&& m1 ≠ 0 ∨ m4 &&& m2 ≠ 0 ∨ m4 &&& m3 ≠ 0) := by
  decide +kernel

def has3 (x m1 m2 m3 : Nat) : Prop := x = m1 ∨ x = m2 ∨ x = m3

instance (x m1 m2 m3 : Nat) : Decidable (has3 x m1 m2 m3) := by unfold has3; infer_instance

/-- Een disjunct drietal dat punt 0 mijdt, bevat 66 en {12,48} of {20,40}. -/
theorem F5_0 : ∀ m1 ∈ S20, ∀ m2 ∈ S20, ∀ m3 ∈ S20, m1 ≠ m2 → m1 ≠ m3 → m2 ≠ m3 →
    m1 &&& m2 = 0 → m1 &&& m3 = 0 → m2 &&& m3 = 0 →
    m1.testBit 0 = false → m2.testBit 0 = false → m3.testBit 0 = false →
    has3 66 m1 m2 m3 ∧ ((has3 12 m1 m2 m3 ∧ has3 48 m1 m2 m3) ∨
      (has3 20 m1 m2 m3 ∧ has3 40 m1 m2 m3)) := by
  decide +kernel

/-- Idem voor punt 1, met 65. -/
theorem F5_1 : ∀ m1 ∈ S20, ∀ m2 ∈ S20, ∀ m3 ∈ S20, m1 ≠ m2 → m1 ≠ m3 → m2 ≠ m3 →
    m1 &&& m2 = 0 → m1 &&& m3 = 0 → m2 &&& m3 = 0 →
    m1.testBit 1 = false → m2.testBit 1 = false → m3.testBit 1 = false →
    has3 65 m1 m2 m3 ∧ ((has3 12 m1 m2 m3 ∧ has3 48 m1 m2 m3) ∨
      (has3 20 m1 m2 m3 ∧ has3 40 m1 m2 m3)) := by
  decide +kernel

/-- De lijnen die 0 en 1 mijden. -/
theorem L6_fact : ∀ m ∈ S20, m.testBit 0 = false → m.testBit 1 = false →
    m = 12 ∨ m = 20 ∨ m = 40 ∨ m = 48 ∨ m = 88 ∨ m = 100 := by decide

/-- De enige disjuncte paren die 0 en 1 mijden. -/
theorem F6 : ∀ m1 ∈ S20, ∀ m2 ∈ S20, m1 ≠ m2 → m1 &&& m2 = 0 →
    m1.testBit 0 = false → m1.testBit 1 = false →
    m2.testBit 0 = false → m2.testBit 1 = false →
    (m1 = 12 ∧ m2 = 48) ∨ (m1 = 48 ∧ m2 = 12) ∨ (m1 = 20 ∧ m2 = 40) ∨ (m1 = 40 ∧ m2 = 20) := by
  decide

/-- Lijnen door p ∈ {2..5} buiten {12,20,40,48}: drie; door 6 buiten {65,66}: twee. -/
theorem rest4 : ∀ p < 7, 2 ≤ p → p ≤ 5 →
    (S20.filter (fun m => m.testBit p && !(m == 12 || m == 20 || m == 40 || m == 48))).length = 3 := by
  decide

theorem rest6 : (S20.filter (fun m => m.testBit 6 && !(m == 65 || m == 66))).length = 2 := by
  decide

/-! ## Lijsthulpen -/

theorem len_filter_mono {l : List Nat} {p q : Nat → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    cases hpx : p x <;> cases hqx : q x
    · simpa [hpx, hqx] using ih'
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd (hx hpx) (by simp [hqx])
    · simp only [↓reduceIte, List.length_cons]; omega

theorem all_of_len_eq {l : List Nat} {p q : Nat → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true)
    (heq : (l.filter p).length = (l.filter q).length) : ∀ x ∈ l, q x = true → p x = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have mono := len_filter_mono (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons] at heq
    intro y hy hq
    rcases List.mem_cons.1 hy with rfl | hy'
    · by_contra hp
      simp only [Bool.not_eq_true] at hp
      rw [hp, hq] at heq
      simp at heq
      omega
    · cases hpx : p x <;> cases hqx : q x
      · simp only [hpx, hqx] at heq
        exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by simpa using heq) y hy' hq
      · simp only [hpx, hqx] at heq; simp at heq; omega
      · exact absurd (hx hpx) (by simp [hqx])
      · simp only [hpx, hqx] at heq
        exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by simpa using heq) y hy' hq

theorem two_mem {l : List Nat} (hn : l.Nodup) (h : 2 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h
  · simp at h
  · obtain ⟨ha, -⟩ := List.nodup_cons.1 hn
    exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self,
      fun e => ha (e ▸ List.mem_cons_self)⟩

theorem three_mem {l : List Nat} (hn : l.Nodup) (h : 3 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · obtain ⟨ha, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨hb, -⟩ := List.nodup_cons.1 hn'
    refine ⟨a, by simp, b, by simp, c, by simp, ?_, ?_, ?_⟩
    · intro e; apply ha; rw [e]; simp
    · intro e; apply ha; rw [e]; simp
    · intro e; apply hb; rw [e]; simp

theorem four_mem {l : List Nat} (hn : l.Nodup) (h : 4 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, ∃ d ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · obtain ⟨ha, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨hb, hn''⟩ := List.nodup_cons.1 hn'
    obtain ⟨hc, -⟩ := List.nodup_cons.1 hn''
    refine ⟨a, by simp, b, by simp, c, by simp, d, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; apply ha; rw [e]; simp
    · intro e; apply ha; rw [e]; simp
    · intro e; apply hb; rw [e]; simp
    · intro e; apply ha; rw [← e]; simp
    · intro e; apply hb; rw [← e]; simp
    · intro e; apply hc; rw [← e]; simp

/-! ## De klassentoewijzing f -/

def dF (f : Nat → Int) : List (Nat × Int) := S20.map (fun m => (m, f m))
def Rlist (f : Nat → Int) (a : Nat) : List Nat := S20.filter (fun m => f m == (a : Int))
def Rl (f : Nat → Int) (a : Nat) : Nat := (Rlist f a).length
def Ol (f : Nat → Int) (p : Nat) : Nat :=
  (S20.filter (fun m => decide (f m < 0) && m.testBit p)).length
def covF (f : Nat → Int) (a p : Nat) : Bool := S20.any (fun m => f m == (a : Int) && m.testBit p)
def AllOut (f : Nat → Int) (p : Nat) : Prop := ∀ m ∈ S20, m.testBit p = true → f m < 0
/-- Geldigheid: lijnen met hetzelfde anker zijn buiten L disjunct. -/
def Valid (f : Nat → Int) : Prop :=
  ∀ m ∈ S20, ∀ m' ∈ S20, m ≠ m' → 0 ≤ f m → f m = f m' → m &&& m' = 0

theorem mem_Rlist {f : Nat → Int} {a m : Nat} : m ∈ Rlist f a ↔ m ∈ S20 ∧ f m = a := by
  simp [Rlist]

theorem Rlist_nodup (f : Nat → Int) (a : Nat) : (Rlist f a).Nodup := S20_nodup.filter _

theorem not_covF {f : Nat → Int} {a p : Nat} (h : covF f a p = false) :
    ∀ m ∈ S20, f m = a → m.testBit p = false := by
  intro m hm hfm
  by_contra hb
  simp only [Bool.not_eq_false] at hb
  have : covF f a p = true := List.any_eq_true.2 ⟨m, hm, by simp [hfm, hb]⟩
  rw [this] at h; exact Bool.noConfusion h

theorem Ol_le_Dg (f : Nat → Int) (p : Nat) : Ol f p ≤ Dg p :=
  len_filter_mono (fun x _ h => by simp only [Bool.and_eq_true] at h; exact h.2)

theorem allOut_of_eq {f : Nat → Int} {p : Nat} (h : Ol f p = Dg p) : AllOut f p := by
  intro m hm hb
  have := all_of_len_eq (l := S20) (p := fun m => decide (f m < 0) && m.testBit p)
    (q := fun m => m.testBit p) (fun x _ h => by simp only [Bool.and_eq_true] at h; exact h.2) h
    m hm hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1


/-! ## Koppeling tussen `fam (dF f)` en f -/

theorem mem_fam (d : List (Nat × Int)) (N : Line) : N ∈ fam d ↔ N = Lfix ∨
    (∃ e ∈ d, N = line (hpMask e)) ∨
    ∃ a < 6, ∃ y < 7, coveredB d a y = false ∧ N = line (2 ^ a ||| 2 ^ (6 + y)) := by
  simp only [fam, famMasks, List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_append,
    crossMasks, List.mem_flatMap, List.mem_range, List.mem_filter]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases hm with rfl | ⟨e, he, rfl⟩ | ⟨a, ha, y, ⟨hy, hc⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, y, hy, by simpa using hc, rfl⟩)
  · rintro (rfl | ⟨e, he, rfl⟩ | ⟨a, ha, y, hy, hc, rfl⟩)
    · exact ⟨63, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨e, he, rfl⟩), rfl⟩
    · exact ⟨_, Or.inr (Or.inr ⟨a, ha, y, ⟨hy, by simp [hc]⟩, rfl⟩), rfl⟩

theorem hp_of_two (d : List (Nat × Int)) (N : Line) (hN : N ∈ fam d)
    (two : 2 ≤ (N \ Lfix).card) : ∃ e ∈ d, N = line (hpMask e) := by
  rcases (mem_fam d N).1 hN with rfl | h | ⟨a, ha, y, hy, -, rfl⟩
  · simp at two
  · exact h
  · rw [cross_sdiff a y ha hy] at two; omega

theorem hp_mem (f : Nat → Int) {m : Nat} (hm : m ∈ S20) :
    line (hpMask (m, f m)) ∈ fam (dF f) :=
  (mem_fam _ _).2 (Or.inr (Or.inl ⟨(m, f m), List.mem_map.2 ⟨m, hm, rfl⟩, rfl⟩))

section Link
variable (f : Nat → Int) (hr : ∀ m ∈ S20, -1 ≤ f m ∧ f m < 6)
include hr

theorem o_le (x : Fin 13) (_hx : 6 ≤ x.val) : o (fam (dF f)) Lfix x ≤ Ol f (x.val - 6) := by
  unfold o Ol
  have sub : thru (Out (fam (dF f)) Lfix) x ⊆
      ((S20.filter (fun m => decide (f m < 0) && m.testBit (x.val - 6))).map
        (fun m => line (hpMask (m, f m)))).toFinset := by
    intro N hN
    obtain ⟨hO, hxN⟩ := mem_thru.1 hN
    obtain ⟨hNF, hdis⟩ := mem_filter.1 hO
    rw [List.mem_toFinset, List.mem_map]
    rcases (mem_fam _ N).1 hNF with rfl | ⟨e, he, rfl⟩ | ⟨a, ha, y, hy, -, rfl⟩
    · exfalso
      have h0 : (⟨0, by omega⟩ : Fin 13) ∈ Lfix := by rw [mem_Lfix]; norm_num
      exact disjoint_left.1 hdis h0 h0
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
      have hc := hr m hm
      by_cases hf : f m < 0
      · refine ⟨m, List.mem_filter.2 ⟨hm, ?_⟩, rfl⟩
        rcases (mem_hp m (f m) x).1 hxN with ⟨h0, -⟩ | ⟨-, hb⟩
        · omega
        · simp [hf, hb]
      · exfalso
        let A : Fin 13 := ⟨(f m).toNat, by omega⟩
        have hA : A ∈ line (hpMask (m, f m)) := (mem_hp m (f m) A).2 (Or.inl ⟨by omega, rfl⟩)
        have hAL : A ∈ Lfix := by rw [mem_Lfix]; show (f m).toNat < 6; omega
        exact disjoint_left.1 hdis hA hAL
    · exfalso
      let A : Fin 13 := ⟨a, by omega⟩
      have hA : A ∈ line (2 ^ a ||| 2 ^ (6 + y)) := (mem_cross a y A).2 (Or.inl rfl)
      have hAL : A ∈ Lfix := by rw [mem_Lfix]; show a < 6; omega
      exact disjoint_left.1 hdis hA hAL
  calc (thru (Out (fam (dF f)) Lfix) x).card ≤ _ := card_le_card sub
    _ ≤ _ := List.toFinset_card_le _
    _ = _ := List.length_map _

omit hr in
theorem r_le (a : Fin 13) (ha : a.val < 6) : r (fam (dF f)) Lfix a ≤ Rl f a.val := by
  unfold r Rl
  have sub : thru (Anc (fam (dF f)) Lfix) a ⊆
      ((Rlist f a.val).map (fun m => line (hpMask (m, f m)))).toFinset := by
    intro N hN
    obtain ⟨hA, haN⟩ := mem_thru.1 hN
    obtain ⟨hNF, hne, -, two⟩ := mem_filter.1 hA
    rw [List.mem_toFinset, List.mem_map]
    rcases (mem_fam _ N).1 hNF with rfl | ⟨e, he, rfl⟩ | ⟨b, hb, y, hy, -, rfl⟩
    · exact absurd rfl hne
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
      refine ⟨m, mem_Rlist.2 ⟨hm, ?_⟩, rfl⟩
      rcases (mem_hp m (f m) a).1 haN with ⟨h0, hv⟩ | ⟨h6, -⟩
      · omega
      · omega
    · exfalso; rw [cross_sdiff b y hb hy] at two; omega
  calc (thru (Anc (fam (dF f)) Lfix) a).card ≤ _ := card_le_card sub
    _ ≤ _ := List.toFinset_card_le _
    _ = _ := List.length_map _

theorem covered_of_covF {a p : Nat} (ha : a < 6) (hp : p < 7) (h : covF f a p = true) :
    EFL13C9Census.covered (fam (dF f)) Lfix ⟨a, by omega⟩ ⟨6 + p, by omega⟩ := by
  obtain ⟨m, hm, hb⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hfm, hbit⟩ := hb
  have hc := hr m hm
  have hA : (⟨a, by omega⟩ : Fin 13) ∈ line (hpMask (m, f m)) :=
    (mem_hp _ _ _).2 (Or.inl ⟨by omega, by simp [hfm]⟩)
  have hX : (⟨6 + p, by omega⟩ : Fin 13) ∈ line (hpMask (m, f m)) :=
    (mem_hp _ _ _).2 (Or.inr ⟨by simp, by simpa using hbit⟩)
  unfold EFL13C9Census.covered
  refine ⟨line (hpMask (m, f m)), mem_filter.2 ⟨hp_mem f hm, ?_, ?_, ?_⟩, hA, hX⟩
  · intro e
    have := hX
    rw [e, mem_Lfix] at this
    simp at this
  · exact not_disjoint_iff.2 ⟨_, hA, by rw [mem_Lfix]; simpa⟩
  · rw [hp_sdiff m (f m) (by omega)]; exact S20_two m hm

theorem disj_of_space (g : Space (fam (dF f))) : Valid f := by
  intro m hm m' hm' ne h0 he
  by_contra hand
  obtain ⟨y, hy, hb, hb'⟩ := S20_meet m hm m' hm' hand
  have hc := hr m hm
  have hc' := hr m' hm'
  let A : Fin 13 := ⟨(f m).toNat, by omega⟩
  let X : Fin 13 := ⟨6 + y, by omega⟩
  have AX : A ≠ X := fun e => by
    have := congrArg Fin.val e
    simp only [A, X] at this
    omega
  have hAN : A ∈ line (hpMask (m, f m)) := (mem_hp _ _ _).2 (Or.inl ⟨h0, rfl⟩)
  have hAN' : A ∈ line (hpMask (m', f m')) :=
    (mem_hp _ _ _).2 (Or.inl ⟨by omega, by simp only [A]; omega⟩)
  have hXN : X ∈ line (hpMask (m, f m)) :=
    (mem_hp _ _ _).2 (Or.inr ⟨by simp [X], by simpa [X] using hb⟩)
  have hXN' : X ∈ line (hpMask (m', f m')) :=
    (mem_hp _ _ _).2 (Or.inr ⟨by simp [X], by simpa [X] using hb'⟩)
  have eq := g.eq (hp_mem f hm) (hp_mem f hm') AX hAN hXN hAN' hXN'
  have e2 : outerLine m = outerLine m' := by
    rw [← hp_sdiff m (f m) hc.2, ← hp_sdiff m' (f m') hc'.2, eq]
  obtain ⟨z, hz, hne⟩ := S20_sep m hm m' hm' ne
  let Z : Fin 13 := ⟨6 + z, by omega⟩
  apply hne
  cases hmz : m.testBit z <;> cases hmz' : m'.testBit z
  · rfl
  · exfalso
    have hZ : Z ∈ outerLine m' := (mem_outer m' Z).2 ⟨by simp [Z], by simpa [Z] using hmz'⟩
    rw [← e2, mem_outer] at hZ
    simp [Z, hmz] at hZ
  · exfalso
    have hZ : Z ∈ outerLine m := (mem_outer m Z).2 ⟨by simp [Z], by simpa [Z] using hmz⟩
    rw [e2, mem_outer] at hZ
    simp [Z, hmz'] at hZ
  · rfl

theorem copy_pair (x : Fin 13) (hx : x ∈ EFL13C9Census.copyPts (fam (dF f)) Lfix) :
    6 ≤ x.val ∧ ∃ a < 6, covF f a (x.val - 6) = false ∧ 8 ≤ Rl f a + Ol f (x.val - 6) := by
  unfold EFL13C9Census.copyPts at hx
  obtain ⟨hxX, a, haL, hdem, hneed⟩ := mem_filter.1 hx
  have hx6 : 6 ≤ x.val := by
    have := (mem_sdiff.1 hxX).2
    rw [mem_Lfix] at this
    omega
  have ha6 : a.val < 6 := (mem_Lfix a).1 haL
  unfold EFL13C9Census.demand at hdem
  obtain ⟨-, -, hcov⟩ := mem_filter.1 hdem
  refine ⟨hx6, a.val, ha6, ?_, ?_⟩
  · by_contra hc
    simp only [Bool.not_eq_false] at hc
    apply hcov
    have := covered_of_covF f hr ha6 (by omega : x.val - 6 < 7) hc
    have e2 : (⟨6 + (x.val - 6), by omega⟩ : Fin 13) = x := Fin.ext (by simp; omega)
    rw [e2] at this
    exact this
  · unfold EFL13C9Census.need at hneed
    have h1 := r_le f a ha6
    have h2 := o_le f hr x hx6
    omega

end Link

def tf (f : Nat → Int) (e : Fin 13 × Fin 13) : Nat :=
  if covF f e.1.val (e.2.val - 6) then 0 else Rl f e.1.val + Ol f (e.2.val - 6) - 7

def Kf (f : Nat → Int) : ℤ := ∑ e ∈ Lfix ×ˢ (univ \ Lfix), (tf f e : ℤ)

theorem K_le (f : Nat → Int) (hr : ∀ m ∈ S20, -1 ≤ f m ∧ f m < 6) :
    EFL13C9Census.K (fam (dF f)) Lfix ≤ Kf f := by
  unfold EFL13C9Census.K Kf
  calc _ ≤ ∑ e ∈ EFL13C9Census.demand (fam (dF f)) Lfix, (tf f e : ℤ) := by
        apply sum_le_sum
        intro e he
        have he' := he
        unfold EFL13C9Census.demand at he'
        obtain ⟨hprod, -, hcov⟩ := mem_filter.1 he'
        obtain ⟨heL, heX⟩ := mem_product.1 hprod
        have ha6 : e.1.val < 6 := (mem_Lfix _).1 heL
        have hx6 : 6 ≤ e.2.val := by
          have := (mem_sdiff.1 heX).2
          rw [mem_Lfix] at this
          omega
        have hcf : covF f e.1.val (e.2.val - 6) = false := by
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          apply hcov
          have := covered_of_covF f hr ha6 (by omega : e.2.val - 6 < 7) hc
          have e2 : (⟨6 + (e.2.val - 6), by omega⟩ : Fin 13) = e.2 := Fin.ext (by simp; omega)
          rw [e2] at this
          exact this
        unfold tf
        rw [hcf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold EFL13C9Census.need
        have h1 := r_le f e.1 ha6
        have h2 := o_le f hr e.2 hx6
        apply max_le
        · omega
        · omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by omega)

/-! ## Telling: som van indicatoren -/

theorem sum_le_card {T P : Finset (Fin 13 × Fin 13)} {t : Fin 13 × Fin 13 → Nat}
    (h : ∀ e ∈ T, t e ≤ if e ∈ P then 1 else 0) : ∑ e ∈ T, (t e : ℤ) ≤ P.card := by
  calc ∑ e ∈ T, (t e : ℤ) ≤ ∑ e ∈ T, (if e ∈ P then (1 : ℤ) else 0) := by
        apply sum_le_sum
        intro e he
        have := h e he
        split_ifs at this ⊢ <;> omega
    _ = ((T.filter (· ∈ P)).card : ℤ) := by rw [sum_boole]
    _ ≤ P.card := by exact_mod_cast card_le_card (fun x hx => (mem_filter.1 hx).2)

theorem card_pair_le (u v : Fin 13 × Fin 13) : ({u, v} : Finset (Fin 13 × Fin 13)).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

/-! ## De verkleining: twee kopiepunten dwingen Out door 0 en 1 -/

theorem nb {m p : Nat} (h : m.testBit p = false) (c : m.testBit p = true) : False := by
  rw [h] at c; exact Bool.false_ne_true c

theorem Rl_le3 {f : Nat → Int} (hv : Valid f) (a : Nat) : Rl f a ≤ 3 := by
  by_contra h
  push Not at h
  obtain ⟨m1, h1, m2, h2, m3, h3, m4, h4, d12, d13, d23, d41, d42, d43⟩ :=
    four_mem (Rlist_nodup f a) (by unfold Rl at h; omega)
  rw [mem_Rlist] at h1 h2 h3 h4
  have dj : ∀ {x y : Nat}, x ∈ S20 → y ∈ S20 → x ≠ y → f x = a → f y = a → x &&& y = 0 :=
    fun hx hy ne fx fy => hv _ hx _ hy ne (by rw [fx]; omega) (by rw [fx, fy])
  rcases F4 m1 h1.1 m2 h2.1 m3 h3.1 d12 d13 d23 (dj h1.1 h2.1 d12 h1.2 h2.2)
    (dj h1.1 h3.1 d13 h1.2 h3.2) (dj h2.1 h3.1 d23 h2.2 h3.2) m4 h4.1 d41 d42 d43 with c | c | c
  · exact c (dj h4.1 h1.1 d41 h4.2 h1.2)
  · exact c (dj h4.1 h2.1 d42 h4.2 h2.2)
  · exact c (dj h4.1 h3.1 d43 h4.2 h3.2)

/-- Drie paarsgewijs disjuncte lijnen met anker a. -/
theorem triple_of {f : Nat → Int} (hv : Valid f) {a : Nat} (h : 3 ≤ Rl f a) :
    ∃ m1 ∈ S20, ∃ m2 ∈ S20, ∃ m3 ∈ S20, m1 ≠ m2 ∧ m1 ≠ m3 ∧ m2 ≠ m3 ∧
      m1 &&& m2 = 0 ∧ m1 &&& m3 = 0 ∧ m2 &&& m3 = 0 ∧ f m1 = a ∧ f m2 = a ∧ f m3 = a := by
  obtain ⟨m1, h1, m2, h2, m3, h3, d12, d13, d23⟩ := three_mem (Rlist_nodup f a) h
  rw [mem_Rlist] at h1 h2 h3
  have dj : ∀ {x y : Nat}, x ∈ S20 → y ∈ S20 → x ≠ y → f x = a → f y = a → x &&& y = 0 :=
    fun hx hy ne fx fy => hv _ hx _ hy ne (by rw [fx]; omega) (by rw [fx, fy])
  exact ⟨m1, h1.1, m2, h2.1, m3, h3.1, d12, d13, d23, dj h1.1 h2.1 d12 h1.2 h2.2,
    dj h1.1 h3.1 d13 h1.2 h3.2, dj h2.1 h3.1 d23 h2.2 h3.2, h1.2, h2.2, h3.2⟩

theorem avoid_of_allOut {f : Nat → Int} {p : Nat} (hall : AllOut f p) {m : Nat} (hm : m ∈ S20)
    (h0 : 0 ≤ f m) : m.testBit p = false := by
  by_contra hb
  simp only [Bool.not_eq_false] at hb
  have := hall m hm hb
  omega

/-- Ligt alles door p in Out, dan ligt alles door het andere kopiepunt q in Out, en q ∈ {0,1}. -/
theorem ao {f : Nat → Int} (hv : Valid f) {p q b : Nat} (hp7 : p < 7) (hq7 : q < 7) (hpq : p ≠ q)
    (hall : AllOut f p) (hcov : covF f b q = false) (h8 : 8 ≤ Rl f b + Ol f q) :
    AllOut f q ∧ (q = 0 ∨ q = 1) := by
  have hRl : Rl f b ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨m1, h1, m2, h2, m3, h3, d12, d13, d23, j12, j13, j23, f1, f2, f3⟩ :=
      triple_of hv (by omega : 3 ≤ Rl f b)
    have np := fun {m} (hm : m ∈ S20) (fm : f m = b) => avoid_of_allOut hall hm (by rw [fm]; omega)
    have nq := not_covF hcov
    rcases F3 m1 h1 m2 h2 m3 h3 d12 d13 d23 j12 j13 j23 ⟨p, hp7⟩ ⟨q, hq7⟩
      (fun e => hpq (congrArg Fin.val e)) with c | c | c | c | c | c
    · exact nb (np h1 f1) c
    · exact nb (np h2 f2) c
    · exact nb (np h3 f3) c
    · exact nb (nq m1 h1 f1) c
    · exact nb (nq m2 h2 f2) c
    · exact nb (nq m3 h3 f3) c
  have hD := Ol_le_Dg f q
  have hq01 := Dg_big q hq7 (by omega)
  have hD6 := Dg_le q hq7
  exact ⟨allOut_of_eq (by omega), hq01⟩

theorem ol_lt {f : Nat → Int} {p : Nat} (h : ¬ AllOut f p) : Ol f p < Dg p :=
  lt_of_le_of_ne (Ol_le_Dg f p) (fun e => h (allOut_of_eq e))

/-- De uitgesloten tak: o(0) = o(1) = 5 geeft K ≤ 2. -/
theorem b2_contra {f : Nat → Int} (hv : Valid f) (_hr : ∀ m ∈ S20, -1 ≤ f m ∧ f m < 6)
    {a b : Nat} (ha6 : a < 6) (hb6 : b < 6) (hO0 : Ol f 0 ≤ 5) (hO1 : Ol f 1 ≤ 5)
    (hca : covF f a 0 = false) (h8a : 8 ≤ Rl f a + Ol f 0)
    (hcb : covF f b 1 = false) (h8b : 8 ≤ Rl f b + Ol f 1) : Kf f ≤ 2 := by
  -- de klasse van a bevat 66 en een paar; die van b bevat 65 en een paar
  have trip0 : ∀ c : Nat, covF f c 0 = false → 3 ≤ Rl f c → f 66 = c ∧
      ((f 12 = c ∧ f 48 = c) ∨ (f 20 = c ∧ f 40 = c)) := by
    intro c hc h3
    obtain ⟨m1, h1, m2, h2, m3, h3', d12, d13, d23, j12, j13, j23, f1, f2, f3⟩ := triple_of hv h3
    have nq := not_covF hc
    obtain ⟨h66, hpair⟩ := F5_0 m1 h1 m2 h2 m3 h3' d12 d13 d23 j12 j13 j23
      (nq m1 h1 f1) (nq m2 h2 f2) (nq m3 h3' f3)
    have get : ∀ x, has3 x m1 m2 m3 → f x = c := by
      rintro x (rfl | rfl | rfl) <;> assumption
    rcases hpair with ⟨h12, h48⟩ | ⟨h20, h40⟩
    · exact ⟨get 66 h66, Or.inl ⟨get 12 h12, get 48 h48⟩⟩
    · exact ⟨get 66 h66, Or.inr ⟨get 20 h20, get 40 h40⟩⟩
  have trip1 : ∀ c : Nat, covF f c 1 = false → 3 ≤ Rl f c → f 65 = c ∧
      ((f 12 = c ∧ f 48 = c) ∨ (f 20 = c ∧ f 40 = c)) := by
    intro c hc h3
    obtain ⟨m1, h1, m2, h2, m3, h3', d12, d13, d23, j12, j13, j23, f1, f2, f3⟩ := triple_of hv h3
    have nq := not_covF hc
    obtain ⟨h65, hpair⟩ := F5_1 m1 h1 m2 h2 m3 h3' d12 d13 d23 j12 j13 j23
      (nq m1 h1 f1) (nq m2 h2 f2) (nq m3 h3' f3)
    have get : ∀ x, has3 x m1 m2 m3 → f x = c := by
      rintro x (rfl | rfl | rfl) <;> assumption
    rcases hpair with ⟨h12, h48⟩ | ⟨h20, h40⟩
    · exact ⟨get 65 h65, Or.inl ⟨get 12 h12, get 48 h48⟩⟩
    · exact ⟨get 65 h65, Or.inr ⟨get 20 h20, get 40 h40⟩⟩
  have hRa := Rl_le3 hv a
  have hRb := Rl_le3 hv b
  obtain ⟨f66, pa⟩ := trip0 a hca (by omega)
  obtain ⟨f65, pb⟩ := trip1 b hcb (by omega)
  have hab : a ≠ b := by
    intro e
    have := hv 65 (by decide) 66 (by decide) (by decide) (by rw [f65]; omega) (by rw [f65, f66, e])
    exact absurd this (by decide)
  -- de vier lijnen 12, 20, 40, 48 zijn verankerd
  have anch : 0 ≤ f 12 ∧ 0 ≤ f 20 ∧ 0 ≤ f 40 ∧ 0 ≤ f 48 := by
    rcases pa with ⟨a12, a48⟩ | ⟨a20, a40⟩ <;> rcases pb with ⟨b12, b48⟩ | ⟨b20, b40⟩
    · exact absurd (by rw [← a12, b12] : (a : Int) = b) (by omega)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · exact absurd (by rw [← a20, b20] : (a : Int) = b) (by omega)
  obtain ⟨n12, n20, n40, n48⟩ := anch
  have hO25 : ∀ p, 2 ≤ p → p ≤ 5 → Ol f p ≤ 3 := by
    intro p hp2 hp5
    rw [← rest4 p (by omega) hp2 hp5]
    apply len_filter_mono
    intro m hm h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [h.2, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rintro rfl <;> omega
  have hO6 : Ol f 6 ≤ 2 := by
    rw [← rest6]
    apply len_filter_mono
    intro m hm h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [h.2, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> omega
  let A : Fin 13 := ⟨a, by omega⟩
  let B : Fin 13 := ⟨b, by omega⟩
  have bound : ∀ e ∈ Lfix ×ˢ (univ \ Lfix),
      tf f e ≤ if e ∈ ({(A, 6), (B, 7)} : Finset (Fin 13 × Fin 13)) then 1 else 0 := by
    intro e he
    obtain ⟨heL, heX⟩ := mem_product.1 he
    have hc6 : e.1.val < 6 := (mem_Lfix _).1 heL
    have hx6 : 6 ≤ e.2.val := by
      have := (mem_sdiff.1 heX).2
      rw [mem_Lfix] at this
      omega
    have hR := Rl_le3 hv e.1.val
    have hp7 : e.2.val - 6 < 7 := by omega
    unfold tf
    by_cases hcv : covF f e.1.val (e.2.val - 6) = true
    · simp only [hcv, ↓reduceIte]; exact Nat.zero_le _
    simp only [hcv, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : Rl f e.1.val + Ol f (e.2.val - 6) ≤ 7
    · have : Rl f e.1.val + Ol f (e.2.val - 6) - 7 = 0 := by omega
      rw [this]; exact Nat.zero_le _
    simp only [Bool.not_eq_true] at hcv
    have hp01 : e.2.val - 6 = 0 ∨ e.2.val - 6 = 1 := by
      by_contra hp
      push Not at hp
      by_cases h6 : e.2.val - 6 = 6
      · rw [h6] at hz; omega
      · have := hO25 (e.2.val - 6) (by omega) (by omega); omega
    rcases hp01 with h0 | h1
    · rw [h0] at hcv hz
      obtain ⟨g66, -⟩ := trip0 _ hcv (by omega)
      have q1 : e.1 = A := Fin.ext (by simp only [A]; omega)
      have q2 : e.2 = 6 := Fin.ext (by simp; omega)
      have hin : e ∈ ({(A, 6), (B, 7)} : Finset (Fin 13 × Fin 13)) := by
        rw [show e = (A, 6) from Prod.ext q1 q2]; simp
      simp only [hin, ↓reduceIte]
      rw [h0]; omega
    · rw [h1] at hcv hz
      obtain ⟨g65, -⟩ := trip1 _ hcv (by omega)
      have q1 : e.1 = B := Fin.ext (by simp only [B]; omega)
      have q2 : e.2 = 7 := Fin.ext (by simp; omega)
      have hin : e ∈ ({(A, 6), (B, 7)} : Finset (Fin 13 × Fin 13)) := by
        rw [show e = (B, 7) from Prod.ext q1 q2]; simp
      simp only [hin, ↓reduceIte]
      rw [h1]; omega
  have hs := sum_le_card bound
  have hc2 := card_pair_le (A, 6) (B, 7)
  unfold Kf
  calc _ ≤ _ := hs
    _ ≤ 2 := by exact_mod_cast hc2

/-- **Verkleining.** Twee kopiepunten en K ≥ 3: alle buitenlijnen door 0 en door 1 zijn Out. -/
theorem forced_out {f : Nat → Int} (hv : Valid f) (hr : ∀ m ∈ S20, -1 ≤ f m ∧ f m < 6)
    {p q a b : Nat} (hp7 : p < 7) (hq7 : q < 7) (hpq : p ≠ q) (ha6 : a < 6) (hb6 : b < 6)
    (hca : covF f a p = false) (h8a : 8 ≤ Rl f a + Ol f p)
    (hcb : covF f b q = false) (h8b : 8 ≤ Rl f b + Ol f q)
    (hK : 3 ≤ Kf f) : AllOut f 0 ∧ AllOut f 1 := by
  have both : (p = 0 ∨ p = 1) → (q = 0 ∨ q = 1) → AllOut f p → AllOut f q →
      AllOut f 0 ∧ AllOut f 1 := by
    rintro (rfl | rfl) (rfl | rfl) hp hq
    · exact absurd rfl hpq
    · exact ⟨hp, hq⟩
    · exact ⟨hq, hp⟩
    · exact absurd rfl hpq
  by_cases hAp : AllOut f p
  · obtain ⟨hAq, hq01⟩ := ao hv hp7 hq7 hpq hAp hcb h8b
    obtain ⟨-, hp01⟩ := ao hv hq7 hp7 hpq.symm hAq hca h8a
    exact both hp01 hq01 hAp hAq
  by_cases hAq : AllOut f q
  · obtain ⟨hAp', hp01⟩ := ao hv hq7 hp7 hpq.symm hAq hca h8a
    exact absurd hAp' hAp
  exfalso
  have lp := ol_lt hAp
  have lq := ol_lt hAq
  have Ra := Rl_le3 hv a
  have Rb := Rl_le3 hv b
  have Dp := Dg_le p hp7
  have Dq := Dg_le q hq7
  have hp01 := Dg_big p hp7 (by omega)
  have hq01 := Dg_big q hq7 (by omega)
  rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl
  · exact hpq rfl
  · have := b2_contra hv hr ha6 hb6 (by omega) (by omega) hca h8a hcb h8b; omega
  · have := b2_contra hv hr hb6 ha6 (by omega) (by omega) hcb h8b hca h8a; omega
  · exact hpq rfl

/-! ## Classificatie na de verkleining -/

theorem classify {f : Nat → Int} (hv : Valid f) (_hr : ∀ m ∈ S20, -1 ≤ f m ∧ f m < 6)
    (h0 : AllOut f 0) (h1 : AllOut f 1) (hK : 3 ≤ Kf f) :
    ∃ c1 c2 : Nat, c1 < 6 ∧ c2 < 6 ∧ c1 ≠ c2 ∧ f 12 = c1 ∧ f 48 = c1 ∧ f 20 = c2 ∧ f 40 = c2 := by
  have av : ∀ {m}, m ∈ S20 → 0 ≤ f m → m.testBit 0 = false ∧ m.testBit 1 = false :=
    fun hm h => ⟨avoid_of_allOut h0 hm h, avoid_of_allOut h1 hm h⟩
  have R2 : ∀ c, Rl f c ≤ 2 := by
    intro c
    by_contra h
    push Not at h
    obtain ⟨m1, h1', m2, h2, m3, h3, d12, d13, d23, j12, j13, j23, f1, f2, f3⟩ :=
      triple_of hv (by omega : 3 ≤ Rl f c)
    have z : ∀ {m}, m ∈ S20 → f m = c → m.testBit 0 = false ∧ m.testBit 1 = false :=
      fun hm fm => av hm (by rw [fm]; omega)
    rcases F3 m1 h1' m2 h2 m3 h3 d12 d13 d23 j12 j13 j23 0 1 (by decide) with
      c' | c' | c' | c' | c' | c'
    · exact nb (z h1' f1).1 c'
    · exact nb (z h2 f2).1 c'
    · exact nb (z h3 f3).1 c'
    · exact nb (z h1' f1).2 c'
    · exact nb (z h2 f2).2 c'
    · exact nb (z h3 f3).2 c'
  -- een klasse met twee lijnen is {12,48} of {20,40}
  have pair : ∀ c, 2 ≤ Rl f c → (f 12 = c ∧ f 48 = c) ∨ (f 20 = c ∧ f 40 = c) := by
    intro c h
    obtain ⟨m1, h1', m2, h2, d12⟩ := two_mem (Rlist_nodup f c) h
    rw [mem_Rlist] at h1' h2
    have j := hv _ h1'.1 _ h2.1 d12 (by rw [h1'.2]; omega) (by rw [h1'.2, h2.2])
    have a1 := av h1'.1 (by rw [h1'.2]; omega)
    have a2 := av h2.1 (by rw [h2.2]; omega)
    rcases F6 m1 h1'.1 m2 h2.1 d12 j a1.1 a1.2 a2.1 a2.2 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1'.2, h2.2⟩
    · exact Or.inl ⟨h2.2, h1'.2⟩
    · exact Or.inr ⟨h1'.2, h2.2⟩
    · exact Or.inr ⟨h2.2, h1'.2⟩
  by_contra H
  -- hoogstens één anker met twee lijnen
  have uniq : ∀ c1 c2, c1 < 6 → c2 < 6 → 2 ≤ Rl f c1 → 2 ≤ Rl f c2 → c1 = c2 := by
    intro c1 c2 hc1 hc2 r1 r2
    by_contra ne
    rcases pair c1 r1 with ⟨a12, a48⟩ | ⟨a20, a40⟩ <;>
      rcases pair c2 r2 with ⟨b12, b48⟩ | ⟨b20, b40⟩
    · exact ne (by have := a12.symm.trans b12; omega)
    · exact H ⟨c1, c2, hc1, hc2, ne, a12, a48, b20, b40⟩
    · exact H ⟨c2, c1, hc2, hc1, fun e => ne e.symm, b12, b48, a20, a40⟩
    · exact ne (by have := a20.symm.trans b20; omega)
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin 13, ∀ c, c < 6 → 2 ≤ Rl f c → c = c0.val := by
    by_cases ex : ∃ c, c < 6 ∧ 2 ≤ Rl f c
    · obtain ⟨c, hc, hr2⟩ := ex
      exact ⟨⟨c, by omega⟩, fun c' hc' hr' => uniq c' c hc' hc hr' hr2⟩
    · push Not at ex
      exact ⟨0, fun c hc hr' => absurd hr' (by have := ex c hc; omega)⟩
  have bound : ∀ e ∈ Lfix ×ˢ (univ \ Lfix),
      tf f e ≤ if e ∈ ({(c0, 6), (c0, 7)} : Finset (Fin 13 × Fin 13)) then 1 else 0 := by
    intro e he
    obtain ⟨heL, heX⟩ := mem_product.1 he
    have hc6 : e.1.val < 6 := (mem_Lfix _).1 heL
    have hx6 : 6 ≤ e.2.val := by
      have := (mem_sdiff.1 heX).2
      rw [mem_Lfix] at this
      omega
    have hR := R2 e.1.val
    have hp7 : e.2.val - 6 < 7 := by omega
    have hD := Ol_le_Dg f (e.2.val - 6)
    have hD6 := Dg_le (e.2.val - 6) hp7
    unfold tf
    by_cases hcv : covF f e.1.val (e.2.val - 6) = true
    · simp only [hcv, ↓reduceIte]; exact Nat.zero_le _
    simp only [hcv, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : Rl f e.1.val + Ol f (e.2.val - 6) ≤ 7
    · have : Rl f e.1.val + Ol f (e.2.val - 6) - 7 = 0 := by omega
      rw [this]; exact Nat.zero_le _
    have hp01 := Dg_big (e.2.val - 6) hp7 (by omega)
    have he1 : e.1 = c0 := Fin.ext (hc0 _ hc6 (by omega))
    have hin : e ∈ ({(c0, 6), (c0, 7)} : Finset (Fin 13 × Fin 13)) := by
      rcases hp01 with hz0 | hz1
      · have q2 : e.2 = 6 := Fin.ext (by simp; omega)
        rw [show e = (c0, 6) from Prod.ext he1 q2]; simp
      · have q2 : e.2 = 7 := Fin.ext (by simp; omega)
        rw [show e = (c0, 7) from Prod.ext he1 q2]; simp
    simp only [hin, ↓reduceIte]
    omega
  have hs := sum_le_card bound
  have hc2 := card_pair_le (c0, 6) (c0, 7)
  unfold Kf at hK
  have h2 : (({(c0, 6), (c0, 7)} : Finset (Fin 13 × Fin 13)).card : ℤ) ≤ 2 := by exact_mod_cast hc2
  have := hK.trans (hs.trans h2)
  norm_num at this

/-! ## Ankerhernummering -/

def relab (π : Equiv.Perm (Fin 13)) (c : Int) : Int :=
  if c < 0 then c else ((π ⟨c.toNat % 13, Nat.mod_lt _ (by norm_num)⟩).val : Int)

section Relabel
variable (π : Equiv.Perm (Fin 13)) (hπ : ∀ x : Fin 13, 6 ≤ x.val → π x = x)
include hπ

theorem pi_small (x : Fin 13) : (π x).val < 6 ↔ x.val < 6 := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    rw [hπ x hx] at h
    omega
  · intro h
    by_contra hx
    push Not at hx
    have e1 := hπ (π x) hx
    have e2 := π.injective e1
    rw [e2] at hx
    omega

theorem pi_symm_fix (z : Fin 13) (hz : 6 ≤ z.val) : π.symm z = z := by
  rw [Equiv.symm_apply_eq]; exact (hπ z hz).symm

theorem map_Lfix : Lfix.map π.toEmbedding = Lfix := by
  ext z
  rw [mem_map_equiv, mem_Lfix, mem_Lfix]
  have := pi_small π hπ (π.symm z)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem relab_range (c : Int) (hc : -1 ≤ c ∧ c < 6) : -1 ≤ relab π c ∧ relab π c < 6 := by
  unfold relab
  split_ifs with h
  · exact hc
  · have h1 : (⟨c.toNat % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13).val < 6 := by
      simp only
      omega
    have := (pi_small π hπ _).2 h1
    omega

theorem map_hp (m : Nat) (c : Int) (hc : -1 ≤ c ∧ c < 6) :
    (line (hpMask (m, c))).map π.toEmbedding = line (hpMask (m, relab π c)) := by
  ext z
  rw [mem_map_equiv, mem_hp, mem_hp]
  have hrr := relab_range π hπ c hc
  by_cases hz : 6 ≤ z.val
  · rw [pi_symm_fix π hπ z hz]
    constructor
    · rintro (⟨-, h⟩ | h)
      · omega
      · exact Or.inr h
    · rintro (⟨-, h⟩ | h)
      · exfalso
        unfold relab at h
        split_ifs at h with hneg
        · omega
        · have h1 : (⟨c.toNat % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13).val < 6 := by
            simp only
            omega
          have := (pi_small π hπ _).2 h1
          omega
      · exact Or.inr h
  · have hs : (π.symm z).val < 6 := by
      have := pi_small π hπ (π.symm z)
      rw [Equiv.apply_symm_apply] at this
      exact this.1 (by omega)
    constructor
    · rintro (⟨h0, h⟩ | ⟨h6, -⟩)
      · left
        unfold relab
        have hn : ¬ c < 0 := by omega
        simp only [hn, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        have e : (⟨c.toNat % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13) = π.symm z :=
          Fin.ext (by simp only; omega)
        rw [e, Equiv.apply_symm_apply]
        simp
      · omega
    · rintro (⟨h0, h⟩ | ⟨h6, -⟩)
      · left
        unfold relab at h0 h
        have hn : ¬ c < 0 := by
          intro hc0
          simp only [hc0, ↓reduceIte] at h0
          omega
        simp only [hn, ↓reduceIte] at h
        refine ⟨by omega, ?_⟩
        have e : z = π ⟨c.toNat % 13, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext (by simpa using h)
        rw [e, Equiv.symm_apply_apply]
        simp only
        omega
      · omega

/-- **Hernummering van de ankers.** -/
theorem relabel (d : List (Nat × Int)) (gd : Space (fam d))
    (hrange : ∀ e ∈ d, -1 ≤ e.2 ∧ e.2 < 6) (htwo : ∀ e ∈ d, 2 ≤ (outerLine e.1).card) :
    fam (d.map (fun e => (e.1, relab π e.2))) = EFL13RankSixCatalogue.permFamily π (fam d) := by
  have hLG : Lfix ∈ EFL13RankSixCatalogue.permFamily π (fam d) :=
    mem_image.2 ⟨Lfix, (mem_fam d _).2 (Or.inl rfl), map_Lfix π hπ⟩
  symm
  apply bridge (space_perm π gd) hLG
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact relab_range π hπ e0.2 (hrange e0 he0)
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    rw [← map_hp π hπ e0.1 e0.2 (hrange e0 he0)]
    exact mem_image.2 ⟨_, (mem_fam d _).2 (Or.inr (Or.inl ⟨e0, he0, rfl⟩)), rfl⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    rw [hp_sdiff _ _ (relab_range π hπ e0.2 (hrange e0 he0)).2]
    exact htwo e0 he0
  · intro N hN two
    obtain ⟨N0, hN0, rfl⟩ := mem_image.1 hN
    have e1 : N0.map π.toEmbedding \ Lfix = (N0 \ Lfix).map π.toEmbedding := by
      rw [map_sdiff, map_Lfix π hπ]
    rw [e1, card_map] at two
    obtain ⟨e0, he0, rfl⟩ := hp_of_two d N0 hN0 two
    exact ⟨(e0.1, relab π e0.2), List.mem_map.2 ⟨e0, he0, rfl⟩,
      map_hp π hπ e0.1 e0.2 (hrange e0 he0)⟩

end Relabel

/-- Een permutatie van de ankers met voorgeschreven beelden, die de buitenpunten vasthoudt. -/
theorem perm_ext {k : Nat} (hk : k ≤ 6) (U : Fin k → Fin 13) (hU : Function.Injective U)
    (h6 : ∀ i, (U i).val < 6) :
    ∃ π : Equiv.Perm (Fin 13), (∀ x : Fin 13, 6 ≤ x.val → π x = x) ∧
      ∀ i : Fin k, π ⟨i.val, by omega⟩ = U i := by
  let F0 : Fin k ⊕ Fin 7 → Fin 13 :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨6 + j.val, by omega⟩)
  let G0 : Fin k ⊕ Fin 7 → Fin 13 := Sum.elim U (fun j => ⟨6 + j.val, by omega⟩)
  have hF : Function.Injective F0 := by
    rintro (i | j) (i' | j') h
    · simp only [F0, Sum.elim_inl, Fin.mk.injEq] at h
      exact congrArg Sum.inl (Fin.ext h)
    · simp only [F0, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
      omega
    · simp only [F0, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
      omega
    · simp only [F0, Sum.elim_inr, Fin.mk.injEq] at h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hG : Function.Injective G0 := by
    rintro (i | j) (i' | j') h
    · simp only [G0, Sum.elim_inl] at h
      exact congrArg Sum.inl (hU h)
    · simp only [G0, Sum.elim_inl, Sum.elim_inr] at h
      have := h6 i
      rw [h] at this
      simp at this
    · simp only [G0, Sum.elim_inl, Sum.elim_inr] at h
      have := h6 i'
      rw [← h] at this
      simp at this
    · simp only [G0, Sum.elim_inr, Fin.mk.injEq] at h
      exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair F0 G0 hF hG
  refine ⟨σ, ?_, fun i => hσ (Sum.inl i)⟩
  intro x hx
  have := hσ (Sum.inr ⟨x.val - 6, by omega⟩)
  simp only [F0, G0, Sum.elim_inr] at this
  have e : (⟨6 + (x.val - 6), by omega⟩ : Fin 13) = x := Fin.ext (by simp; omega)
  rw [e] at this
  exact this

/-! ## De enumeratiehypothese, bewezen -/

def pat (v12 v20 v88 v100 : Int) (m : Nat) : Int :=
  if m = 12 ∨ m = 48 then v12 else if m = 20 ∨ m = 40 then v20 else
    if m = 88 then v88 else if m = 100 then v100 else -1

theorem rep0_pat : rep0 = dF (pat 0 1 (-1) (-1)) := by decide
theorem rep1_pat : rep1 = dF (pat 0 1 (-1) 2) := by decide
theorem rep2_pat : rep2 = dF (pat 0 1 2 (-1)) := by decide
theorem rep3_pat : rep3 = dF (pat 0 1 2 3) := by decide

theorem relab_neg (π : Equiv.Perm (Fin 13)) : relab π (-1) = -1 := by simp [relab]

theorem relab_nat (π : Equiv.Perm (Fin 13)) (n : Nat) (hn : n < 6) :
    relab π (n : Int) = ((π ⟨n, by omega⟩).val : Int) := by
  unfold relab
  have : ¬ ((n : Int) < 0) := by omega
  simp only [this, ↓reduceIte, Int.toNat_natCast]
  have e : (⟨n % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13) = ⟨n, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : n < 13))
  rw [e]

theorem pat_agree {f : Nat → Int} {π : Equiv.Perm (Fin 13)}
    (hr : ∀ m ∈ S20, -1 ≤ f m ∧ f m < 6) (h0 : AllOut f 0) (h1 : AllOut f 1)
    {v12 v20 v88 v100 : Int}
    (e12 : f 12 = relab π v12) (e48 : f 48 = relab π v12) (e20 : f 20 = relab π v20)
    (e40 : f 40 = relab π v20) (e88 : f 88 = relab π v88) (e100 : f 100 = relab π v100) :
    ∀ m ∈ S20, f m = relab π (pat v12 v20 v88 v100 m) := by
  intro m hm
  unfold pat
  by_cases a : m = 12 ∨ m = 48
  · rcases a with rfl | rfl <;> simp [e12, e48]
  by_cases b : m = 20 ∨ m = 40
  · rcases b with rfl | rfl <;> simp [e20, e40]
  by_cases c : m = 88
  · subst c; simp [e88]
  by_cases d : m = 100
  · subst d; simp [e100]
  simp only [a, b, c, d, ↓reduceIte, relab_neg]
  have hb : m.testBit 0 = true ∨ m.testBit 1 = true := by
    by_contra hn
    push Not at hn
    simp only [Bool.not_eq_true] at hn
    rcases L6_fact m hm hn.1 hn.2 with h | h | h | h | h | h <;> simp_all
  have hc := hr m hm
  rcases hb with hb | hb
  · have := h0 m hm hb; omega
  · have := h1 m hm hb; omega

theorem fam_dF_eq {f g : Nat → Int} (h : ∀ m ∈ S20, f m = g m) : fam (dF f) = fam (dF g) := by
  unfold dF
  rw [List.map_congr_left (fun m hm => by rw [h m hm])]

theorem dF_relab (π : Equiv.Perm (Fin 13)) (g : Nat → Int) :
    (dF g).map (fun e => (e.1, relab π e.2)) = dF (fun m => relab π (g m)) := by
  unfold dF
  rw [List.map_map]
  rfl

theorem finish {f : Nat → Int} {π : Equiv.Perm (Fin 13)}
    (hπ : ∀ x : Fin 13, 6 ≤ x.val → π x = x) (g : Nat → Int)
    (hpat : ∀ m ∈ S20, f m = relab π (g m)) (gd : Space (fam (dF g)))
    (hrange : ∀ m ∈ S20, -1 ≤ g m ∧ g m < 6) :
    fam (dF f) = EFL13RankSixCatalogue.permFamily π (fam (dF g)) := by
  rw [fam_dF_eq hpat, ← dF_relab]
  apply relabel π hπ (dF g) gd
  · intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    exact hrange m hm
  · intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    exact S20_two m hm

theorem relab_lit (π : Equiv.Perm (Fin 13)) (n : Nat) (hn : n < 6) (C : Fin 13)
    (h : π ⟨n, by omega⟩ = C) : relab π (n : Int) = (C.val : Int) := by
  rw [relab_nat π n hn, h]

theorem pat_range (v12 v20 v88 v100 : Int) (h12 : -1 ≤ v12 ∧ v12 < 6) (h20 : -1 ≤ v20 ∧ v20 < 6)
    (h88 : -1 ≤ v88 ∧ v88 < 6) (h100 : -1 ≤ v100 ∧ v100 < 6) :
    ∀ m ∈ S20, -1 ≤ pat v12 v20 v88 v100 m ∧ pat v12 v20 v88 v100 m < 6 := by
  intro m _
  unfold pat
  split_ifs
  · exact h12
  · exact h20
  · exact h88
  · exact h100
  · norm_num

/-- Sluitstap: een toewijzing die op ankerhernummering na een representant is. -/
theorem close_rep {f : Nat → Int} {k : Nat} (hk : k ≤ 6) (U : Fin k → Fin 13)
    (hU : Function.Injective U) (h6 : ∀ i, (U i).val < 6) (g : Nat → Int)
    (hg : ∀ π : Equiv.Perm (Fin 13), (∀ i : Fin k, π ⟨i.val, by omega⟩ = U i) →
      ∀ m ∈ S20, f m = relab π (g m))
    (d : List (Nat × Int)) (hd : d ∈ reps20) (hdg : d = dF g) (gd : Space (fam d))
    (hrange : ∀ m ∈ S20, -1 ≤ g m ∧ g m < 6) :
    ∃ d ∈ reps20, ∃ π : Equiv.Perm (Fin 13), (∀ x : Fin 13, 6 ≤ x.val → π x = x) ∧
      fam (S20.map (fun m => (m, f m))) = EFL13RankSixCatalogue.permFamily π (fam d) := by
  obtain ⟨π, hπ, hπU⟩ := perm_ext hk U hU h6
  refine ⟨d, hd, π, hπ, ?_⟩
  change fam (dF f) = _
  subst hdg
  exact finish hπ g (hg π hπU) gd hrange

/-- **De enumeratiehypothese van c7 ∩ ruimte 20, bewezen.** -/
theorem enum20 : EnumHyp S20 C7 reps20 := by
  intro f hr hsp hc
  change Space (fam (dF f)) at hsp
  change C7 (fam (dF f)) at hc
  obtain ⟨hK, hcp, -, -⟩ := hc
  have hv := disj_of_space f hr hsp
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega :
    1 < (EFL13C9Census.copyPts (fam (dF f)) Lfix).card)
  obtain ⟨hx6, a, ha6, hca, h8a⟩ := copy_pair f hr x hx
  obtain ⟨hy6, b, hb6, hcb, h8b⟩ := copy_pair f hr y hy
  have hKf : 3 ≤ Kf f := hK.trans (K_le f hr)
  have hpq : x.val - 6 ≠ y.val - 6 := fun e => hxy (Fin.ext (by omega))
  obtain ⟨h0, h1⟩ := forced_out hv hr (by omega) (by omega) hpq ha6 hb6 hca h8a hcb h8b hKf
  obtain ⟨c1, c2, hc1, hc2, ne12, f12, f48, f20, f40⟩ := classify hv hr h0 h1 hKf
  have dist : ∀ {m m' : Nat}, m ∈ S20 → m' ∈ S20 → m ≠ m' → m &&& m' ≠ 0 → 0 ≤ f m →
      f m ≠ f m' := fun hm hm' ne hand h0' he => hand (hv _ hm _ hm' ne h0' he)
  have r88 := hr 88 (by decide)
  have r100 := hr 100 (by decide)
  let C1 : Fin 13 := ⟨c1, by omega⟩
  let C2 : Fin 13 := ⟨c2, by omega⟩
  have e0 : ∀ π : Equiv.Perm (Fin 13), π ⟨0, by omega⟩ = C1 → relab π 0 = c1 := by
    intro π h; have := relab_lit π 0 (by norm_num) C1 h; simpa using this
  have e1 : ∀ π : Equiv.Perm (Fin 13), π ⟨1, by omega⟩ = C2 → relab π 1 = c2 := by
    intro π h; have := relab_lit π 1 (by norm_num) C2 h; simpa using this
  have rn : ∀ π : Equiv.Perm (Fin 13), relab π (-1) = -1 := relab_neg
  rcases lt_or_ge (f 88) 0 with h88 | h88 <;> rcases lt_or_ge (f 100) 0 with h100 | h100
  · -- 88 en 100 onverankerd: rep0
    refine close_rep (k := 2) (by norm_num) ![C1, C2] ?_ ?_ (pat 0 1 (-1) (-1)) ?_ rep0
      (by simp [reps20]) rep0_pat (rep0_pat ▸ real0.1) (pat_range _ _ _ _ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [C1, C2, Fin.ext_iff]
    · intro i; fin_cases i <;> simp [C1, C2, hc1, hc2]
    · intro π hπU
      exact pat_agree hr h0 h1 (by rw [f12, e0 π (hπU 0)]) (by rw [f48, e0 π (hπU 0)])
        (by rw [f20, e1 π (hπU 1)]) (by rw [f40, e1 π (hπU 1)]) (by rw [rn]; omega)
        (by rw [rn]; omega)
  · -- 88 onverankerd, 100 verankerd: rep1
    let c4 := (f 100).toNat
    have f100 : f 100 = c4 := by simp [c4]; omega
    have hc4 : c4 < 6 := by simp [c4]; omega
    let C4 : Fin 13 := ⟨c4, by omega⟩
    have n41 : c4 ≠ c1 := fun e => dist (by decide) (by decide : 12 ∈ S20) (by decide) (by decide)
      h100 (by rw [f100, f12, e])
    have n42 : c4 ≠ c2 := fun e => dist (by decide) (by decide : 20 ∈ S20) (by decide) (by decide)
      h100 (by rw [f100, f20, e])
    have e2 : ∀ π : Equiv.Perm (Fin 13), π ⟨2, by omega⟩ = C4 → relab π 2 = c4 := by
      intro π h; have := relab_lit π 2 (by norm_num) C4 h; simpa using this
    refine close_rep (k := 3) (by norm_num) ![C1, C2, C4] ?_ ?_ (pat 0 1 (-1) 2) ?_ rep1
      (by simp [reps20]) rep1_pat (rep1_pat ▸ real1.1) (pat_range _ _ _ _ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [C1, C2, C4, Fin.ext_iff]
    · intro i; fin_cases i <;> simp [C1, C2, C4, hc1, hc2, hc4]
    · intro π hπU
      exact pat_agree hr h0 h1 (by rw [f12, e0 π (hπU 0)]) (by rw [f48, e0 π (hπU 0)])
        (by rw [f20, e1 π (hπU 1)]) (by rw [f40, e1 π (hπU 1)]) (by rw [rn]; omega)
        (by rw [f100, e2 π (hπU 2)])
  · -- 88 verankerd, 100 onverankerd: rep2
    let c3 := (f 88).toNat
    have f88 : f 88 = c3 := by simp [c3]; omega
    have hc3 : c3 < 6 := by simp [c3]; omega
    let C3 : Fin 13 := ⟨c3, by omega⟩
    have n31 : c3 ≠ c1 := fun e => dist (by decide) (by decide : 12 ∈ S20) (by decide) (by decide)
      h88 (by rw [f88, f12, e])
    have n32 : c3 ≠ c2 := fun e => dist (by decide) (by decide : 20 ∈ S20) (by decide) (by decide)
      h88 (by rw [f88, f20, e])
    have e2 : ∀ π : Equiv.Perm (Fin 13), π ⟨2, by omega⟩ = C3 → relab π 2 = c3 := by
      intro π h; have := relab_lit π 2 (by norm_num) C3 h; simpa using this
    refine close_rep (k := 3) (by norm_num) ![C1, C2, C3] ?_ ?_ (pat 0 1 2 (-1)) ?_ rep2
      (by simp [reps20]) rep2_pat (rep2_pat ▸ real2.1) (pat_range _ _ _ _ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [C1, C2, C3, Fin.ext_iff]
    · intro i; fin_cases i <;> simp [C1, C2, C3, hc1, hc2, hc3]
    · intro π hπU
      exact pat_agree hr h0 h1 (by rw [f12, e0 π (hπU 0)]) (by rw [f48, e0 π (hπU 0)])
        (by rw [f20, e1 π (hπU 1)]) (by rw [f40, e1 π (hπU 1)]) (by rw [f88, e2 π (hπU 2)])
        (by rw [rn]; omega)
  · -- beide verankerd: rep3
    let c3 := (f 88).toNat
    let c4 := (f 100).toNat
    have f88 : f 88 = c3 := by simp [c3]; omega
    have f100 : f 100 = c4 := by simp [c4]; omega
    have hc3 : c3 < 6 := by simp [c3]; omega
    have hc4 : c4 < 6 := by simp [c4]; omega
    let C3 : Fin 13 := ⟨c3, by omega⟩
    let C4 : Fin 13 := ⟨c4, by omega⟩
    have n31 : c3 ≠ c1 := fun e => dist (by decide) (by decide : 12 ∈ S20) (by decide) (by decide)
      h88 (by rw [f88, f12, e])
    have n32 : c3 ≠ c2 := fun e => dist (by decide) (by decide : 20 ∈ S20) (by decide) (by decide)
      h88 (by rw [f88, f20, e])
    have n41 : c4 ≠ c1 := fun e => dist (by decide) (by decide : 12 ∈ S20) (by decide) (by decide)
      h100 (by rw [f100, f12, e])
    have n42 : c4 ≠ c2 := fun e => dist (by decide) (by decide : 20 ∈ S20) (by decide) (by decide)
      h100 (by rw [f100, f20, e])
    have n34 : c3 ≠ c4 := fun e => dist (by decide) (by decide : 100 ∈ S20) (by decide)
      (by decide) h88 (by rw [f88, f100, e])
    have e2 : ∀ π : Equiv.Perm (Fin 13), π ⟨2, by omega⟩ = C3 → relab π 2 = c3 := by
      intro π h; have := relab_lit π 2 (by norm_num) C3 h; simpa using this
    have e3 : ∀ π : Equiv.Perm (Fin 13), π ⟨3, by omega⟩ = C4 → relab π 3 = c4 := by
      intro π h; have := relab_lit π 3 (by norm_num) C4 h; simpa using this
    refine close_rep (k := 4) (by norm_num) ![C1, C2, C3, C4] ?_ ?_ (pat 0 1 2 3) ?_ rep3
      (by simp [reps20]) rep3_pat (rep3_pat ▸ real3.1) (pat_range _ _ _ _ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [C1, C2, C3, C4, Fin.ext_iff]
    · intro i; fin_cases i <;> simp [C1, C2, C3, C4, hc1, hc2, hc3, hc4]
    · intro π hπU
      exact pat_agree hr h0 h1 (by rw [f12, e0 π (hπU 0)]) (by rw [f48, e0 π (hπU 0)])
        (by rw [f20, e1 π (hπU 1)]) (by rw [f40, e1 π (hπU 1)]) (by rw [f88, e2 π (hπU 2)])
        (by rw [f100, e3 π (hπU 3)])

/-- **c7 ∩ ruimte 20, zonder open hypothese.** Dekking na hernummering en een kleuring. -/
theorem r20c7_closed {F : Finset Line} {L : Line} (g : Space F) (hL : L ∈ F)
    (σ : Equiv.Perm (Fin 13)) (hσ : L.map σ.toEmbedding = Lfix)
    (hout : OuterIs (EFL13RankSixCatalogue.permFamily σ F) S20)
    (hc : C7 (EFL13RankSixCatalogue.permFamily σ F)) :
    ∃ d ∈ reps20, ∃ τ : Equiv.Perm (Fin 13),
      F = EFL13RankSixCatalogue.permFamily τ (fam d) ∧ EFL13Completion.Colorable F :=
  r20c7 enum20 g hL σ hσ hout hc


/-! ## Noodzaak van de K-stap (kernel)

In de uitgesloten tak bestaat wel een geldige toewijzing met twee kopieparen (a, 0) en (b, 1)
waarbij niet alles door 0 Out is: klasse 0 = {66, 12, 48}, klasse 1 = {65, 20, 40}, de rest Out.
Daar is de bovengrens Kf precies 2, dus K ≤ 2 en de toewijzing valt buiten c7. -/

def fB (m : Nat) : Int :=
  if m = 66 ∨ m = 12 ∨ m = 48 then 0 else if m = 65 ∨ m = 20 ∨ m = 40 then 1 else -1

instance (f : Nat → Int) (p : Nat) : Decidable (AllOut f p) := by unfold AllOut; infer_instance
instance (f : Nat → Int) : Decidable (Valid f) := by unfold Valid; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem b2_example : Valid fB ∧ covF fB 0 0 = false ∧ 8 ≤ Rl fB 0 + Ol fB 0 ∧
    covF fB 1 1 = false ∧ 8 ≤ Rl fB 1 + Ol fB 1 ∧ ¬ AllOut fB 0 ∧ Kf fB = 2 := by
  decide +kernel


end EFL13R6Brug
