module
public import EFL13.C9.Coverage
public import EFL13.C9.CatalogueDomain
public import EFL13.C9.BeginRow
public import EFL13.C9.C9Projectie
public import EFL13.C9.LLDeg6
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# c9: formele aansluiting van de oorspronkelijke geometrie op de 134 sleutels

Claude Opus 5.5, 6 december 2026. Privé.

`c9_bridge` neemt een `LL.Space F` met de expliciete c9-hypothesen (`C9Hyp`) en levert
een sleutel `k` met `Domain k` en een hernummering `σ` van de dertien punten met
`F = permFamily σ (geometry k)`. Daaruit volgt `c9_colorable` met Codex'
`normalized_c9_colorable` en `colorable_permFamily`.

Opbouw:
* `nine_anchored_and_T_free` (claude-c9-projectie) geeft de negen verankerde W×T-lijnen `C i j`
  en `Disjoint M L`;
* `normalized_first_row_of_space` (Codex, BeginRow) geeft de permutaties `p` van T en `q` van de
  vrije slots;
* rij-, kolom- en gebruiksvoorwaarde worden hier uit lineariteit en `used` (u = 0) afgeleid;
* de gelijkheid van families volgt uit `sub_eq`: G ⊆ F, F lineair en G dekt alle paren;
* het maskerwerk wordt per sleutel gecontroleerd (`keyCheck`, 134 sleutels, `decide +kernel`).
-/

namespace EFL13C9Aansluiting
open Finset LL EFL13C9

/-! ## Labels van `geometry`: buitenpunten 0–6 en ankers 7–12 -/

def x0p : Fin 13 := 0
def wp (i : Fin 3) : Fin 13 := ⟨1 + i.val, by have := i.isLt; omega⟩
def tp (j : Fin 3) : Fin 13 := ⟨4 + j.val, by have := j.isLt; omega⟩
def ap (a : Slot) : Fin 13 := ⟨7 + a.val, by have := a.isLt; omega⟩

def outPts : List (Fin 13) := x0p :: ((List.finRange 3).map wp ++ (List.finRange 3).map tp)
def wpair (i : Fin 3) : List (Fin 13) := ((List.finRange 3).filter (fun i' => i' != i)).map wp

/-- `z` ligt op een verankerde lijn met slot `a` (een W-paar of een W×T-paar). -/
def coveredB (κ : Fin 3 → Fin 3 → Slot) (a : Slot) (z : Fin 13) : Bool :=
  (List.finRange 3).any (fun i => decide (wSlot i = a) && decide (z ∈ wpair i)) ||
  (List.finRange 3).any (fun i => (List.finRange 3).any (fun j =>
    decide (κ i j = a) && (decide (z = wp i) || decide (z = tp j))))

/-- De lijnen van `geometry`, als puntlijsten, structureel opgebouwd uit de slotfunctie `κ`. -/
def ptsOf (κ : Fin 3 → Fin 3 → Slot) : List (List (Fin 13)) :=
  [(List.finRange 6).map ap, (List.finRange 3).map tp] ++
  ((List.finRange 3).map wp ++ (List.finRange 3).map tp).map (fun z => [x0p, z]) ++
  (List.finRange 3).map (fun i => ap (wSlot i) :: wpair i) ++
  (List.finRange 3).flatMap (fun i => (List.finRange 3).map (fun j => [ap (κ i j), wp i, tp j])) ++
  (List.finRange 6).flatMap (fun a =>
    (outPts.filter (fun z => !coveredB κ a z)).map (fun z => [z, ap a]))

def pick3 {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val = 0 then a else if i.val = 1 then b else c

def kfun (k : Key) (i j : Fin 3) : Slot :=
  pick3 (pick3 k.1.1 k.1.2.1 k.1.2.2 j) (pick3 k.2.1.1 k.2.1.2.1 k.2.1.2.2 j)
    (pick3 k.2.2.1 k.2.2.2.1 k.2.2.2.2 j) i

def keyOf (κ : Fin 3 → Fin 3 → Slot) : Key := (slotRow (κ 0), slotRow (κ 1), slotRow (κ 2))

theorem kfun_keyOf (κ : Fin 3 → Fin 3 → Slot) : kfun (keyOf κ) = κ := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ## Controle per sleutel -/

def lineEqB (m : Nat) (l : List (Fin 13)) : Bool :=
  (List.finRange 13).all (fun x => m.testBit x.val == decide (x ∈ l))

def coverB (ms : List Nat) : Bool :=
  (List.finRange 13).all (fun x => (List.finRange 13).all (fun y =>
    x == y || ms.any (fun m => m.testBit x.val && m.testBit y.val)))

/-- Elk masker van `geometry k` is een lijn uit `ptsOf`, en `geometry k` dekt alle paren. -/
def keyCheck (k : Key) : Bool :=
  (masks k).all (fun m => (ptsOf (kfun k)).any (lineEqB m)) && coverB (masks k)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table0 :
    groups0.all (fun g => g.2.all (fun r => keyCheck ((0,3,4), g.1, r.last))) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table1 :
    groups1.all (fun g => g.2.all (fun r => keyCheck ((3,4,5), g.1, r.last))) = true := by
  decide +kernel

theorem keyCheck_of_domain {k : Key} (hk : Domain k) : keyCheck k = true := by
  have hl := domain_listed hk
  rcases k with ⟨a, b, c⟩
  rcases hl with ⟨e, g, hg, hb, r, hr, hc⟩ | ⟨e, g, hg, hb, r, hr, hc⟩
  · have t := List.all_eq_true.mp (List.all_eq_true.mp table0 g hg) r hr
    simp only at e hb hc
    rw [e, ← hb, ← hc]
    exact t
  · have t := List.all_eq_true.mp (List.all_eq_true.mp table1 g hg) r hr
    simp only at e hb hc
    rw [e, ← hb, ← hc]
    exact t

theorem geometry_cover {k : Key} (hk : keyCheck k = true) :
    ∀ x y : Fin 13, x ≠ y → ∃ N ∈ geometry k, x ∈ N ∧ y ∈ N := by
  intro x y xy
  have hc := (Bool.and_eq_true_iff.mp hk).2
  have t := List.all_eq_true.mp (List.all_eq_true.mp hc x (List.mem_finRange x)) y
    (List.mem_finRange y)
  simp only [Bool.or_eq_true, beq_iff_eq] at t
  rcases t with e | t
  · exact absurd e xy
  obtain ⟨m, hm, hb⟩ := List.any_eq_true.mp t
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hb
  refine ⟨EFL13RankSixCatalogue.line m, ?_, EFL13RankSixCatalogue.mem_line.mpr hx,
    EFL13RankSixCatalogue.mem_line.mpr hy⟩
  simp only [geometry, maskFamily, List.mem_toFinset, List.mem_map]
  exact ⟨m, hm, rfl⟩

theorem geometry_pts {k : Key} (hk : keyCheck k = true) {N : Finset (Fin 13)}
    (hN : N ∈ geometry k) : ∃ l ∈ ptsOf (kfun k), N = l.toFinset := by
  simp only [geometry, maskFamily, List.mem_toFinset, List.mem_map] at hN
  obtain ⟨m, hm, rfl⟩ := hN
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hk).1 m hm
  obtain ⟨l, hl, he⟩ := List.any_eq_true.mp t
  refine ⟨l, hl, ?_⟩
  ext x
  have hx := List.all_eq_true.mp he x (List.mem_finRange x)
  simp only [beq_iff_eq] at hx
  rw [EFL13RankSixCatalogue.mem_line, List.mem_toFinset, hx]
  simp

/-! ## Kleine hulpstellingen -/

theorem third : ∀ i i' : Fin 3, i ≠ i' → ∃ t, t ≠ i ∧ t ≠ i' := by decide

theorem exists_ne3 : ∀ i : Fin 3, ∃ i', i' ≠ i := by decide

theorem legal_row (i0 : Slot) {f : Fin 3 → Slot} (inj : Function.Injective f)
    (ok : ∀ j, f j = i0 ∨ 3 ≤ (f j).val) : legal i0 (slotRow f) := by
  have n01 : f 0 ≠ f 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (inj he)
  have n02 : f 0 ≠ f 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (inj he)
  have n12 : f 1 ≠ f 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (inj he)
  constructor
  · intro a ha
    simp only [slotRow, rowList, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact ok _
  · simp [slotRow, rowList, n01, n02, n12]

theorem nodup3 {f : Fin 3 → Slot} (inj : Function.Injective f) : [f 0, f 1, f 2].Nodup := by
  have n01 : f 0 ≠ f 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (inj he)
  have n02 : f 0 ≠ f 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (inj he)
  have n12 : f 1 ≠ f 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (inj he)
  simp [n01, n02, n12]

theorem mem_rows (κ : Fin 3 → Fin 3 → Slot) (i j : Fin 3) :
    κ i j ∈ rowList (keyOf κ).1 ++ rowList (keyOf κ).2.1 ++ rowList (keyOf κ).2.2 := by
  fin_cases i <;> fin_cases j <;> simp [keyOf, slotRow, rowList]

theorem big_of_fix (q : Equiv.Perm Slot) (hq : ∀ i, q (wSlot i) = wSlot i) {b : Slot}
    (hb : 3 ≤ b.val) : 3 ≤ (q b).val := by
  by_contra hc
  push Not at hc
  have e : q b = q (wSlot ⟨(q b).val, hc⟩) := by rw [hq]; exact Fin.ext rfl
  have e2 := congrArg Fin.val (q.injective e)
  simp [wSlot] at e2
  omega

theorem fix_symm (q : Equiv.Perm Slot) (hq : ∀ i, q (wSlot i) = wSlot i) (i : Fin 3) :
    q.symm (wSlot i) = wSlot i := by
  rw [Equiv.symm_apply_eq]; exact (hq i).symm

theorem mem_wpair {i i' : Fin 3} (ne : i' ≠ i) : wp i' ∈ wpair i :=
  List.mem_map.2 ⟨i', List.mem_filter.2 ⟨List.mem_finRange _, by simp [ne]⟩, rfl⟩

theorem covered_w {κ : Fin 3 → Fin 3 → Slot} {a : Slot} {i : Fin 3} {z : Fin 13}
    (e : wSlot i = a) (hz : z ∈ wpair i) : coveredB κ a z = true := by
  unfold coveredB
  rw [Bool.or_eq_true]; left
  exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [e, hz]⟩

theorem covered_c {κ : Fin 3 → Fin 3 → Slot} {a : Slot} {i j : Fin 3} {z : Fin 13}
    (e : κ i j = a) (hz : z = wp i ∨ z = tp j) : coveredB κ a z = true := by
  unfold coveredB
  rw [Bool.or_eq_true]; right
  refine List.any_eq_true.mpr ⟨i, List.mem_finRange i,
    List.any_eq_true.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
  rcases hz with rfl | rfl <;> simp [e]

theorem outPts_cases {z : Fin 13} (hz : z ∈ outPts) :
    z = x0p ∨ (∃ i, z = wp i) ∨ ∃ j, z = tp j := by
  simp only [outPts, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
    true_and] at hz
  rcases hz with e | ⟨i, e⟩ | ⟨j, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨i, e.symm⟩)
  · exact Or.inr (Or.inr ⟨j, e.symm⟩)

/-- Twee families: als G ⊆ F, F een lineaire ruimte is en G alle paren dekt, dan F = G. -/
theorem sub_eq {F G : Finset Line} (g : Space F) (sub : G ⊆ F)
    (cov : ∀ x y : P, x ≠ y → ∃ N ∈ G, x ∈ N ∧ y ∈ N) : F = G := by
  ext N
  constructor
  · intro hN
    obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.1 (by have := g.size N hN; omega : 1 < N.card)
    obtain ⟨N', hN', hx', hy'⟩ := cov x y xy
    rw [g.eq hN (sub hN') xy hx hy hx' hy']
    exact hN'
  · exact fun h => sub h

/-! ## De oorspronkelijke c9-hypothesen -/

/-- Expliciete hypothesen van het c9-geval (driehoekstype met N′ = 9), in de vorm van
`LL.Space`. `A` somt de zes punten van `L` op; de W-paarlijn zonder `W i` heeft anker `A i`. -/
structure C9Hyp (F : Finset Line) (L M : Line) where
  g : Space F
  hL : L ∈ F
  hM : M ∈ F
  x0 : P
  W : Fin 3 ↪ P
  T : Fin 3 ↪ P
  A : Fin 6 ↪ P
  anchor : ∀ a, A a ∈ L
  allAnchors : ∀ x ∈ L, ∃ a, A a = x
  outside : ∀ z, z ∉ L ↔ (z = x0 ∨ (∃ i, z = W i) ∨ ∃ j, z = T j)
  x0W : ∀ i, x0 ≠ W i
  x0T : ∀ j, x0 ≠ T j
  apart : ∀ i j, W i ≠ T j
  hMT : M \ L = univ.map T
  kappa0 : ∀ N ∈ Hp F L, x0 ∈ N → N ∈ Out F L ∧ N.card = 2
  wl : ∀ i, insert (A (wSlot i)) ((univ.erase i).map W) ∈ F
  wlClass : ∀ i, A (wSlot i) ∉ M
  nine : EFL13C9Proj.nPrime F L M = 9
  big : 37 ≤ F.card
  used : ∀ x ∈ L, ∃ N ∈ Anc F L, x ∈ N

namespace C9Hyp

variable {F : Finset Line} {L M : Line} (h : C9Hyp F L M)

theorem x0_out : h.x0 ∉ L := (h.outside _).2 (Or.inl rfl)
theorem W_out (i : Fin 3) : h.W i ∉ L := (h.outside _).2 (Or.inr (Or.inl ⟨i, rfl⟩))
theorem T_out (j : Fin 3) : h.T j ∉ L := (h.outside _).2 (Or.inr (Or.inr ⟨j, rfl⟩))
theorem A_ne {a : Slot} {z : P} (hz : z ∉ L) : h.A a ≠ z := fun e => hz (e ▸ h.anchor a)

/-! ### De W-paarlijnen -/

def Wl (i : Fin 3) : Line := insert (h.A (wSlot i)) ((univ.erase i).map h.W)

theorem Wl_mem (i : Fin 3) : h.Wl i ∈ F := h.wl i
theorem Wl_A (i : Fin 3) : h.A (wSlot i) ∈ h.Wl i := mem_insert_self _ _
theorem Wl_W {i i' : Fin 3} (ne : i' ≠ i) : h.W i' ∈ h.Wl i :=
  mem_insert_of_mem (mem_map_of_mem _ (mem_erase.2 ⟨ne, mem_univ _⟩))

theorem Wl_proj (i : Fin 3) : h.Wl i \ L = (univ.erase i).map h.W := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hxL⟩ := mem_sdiff.1 hx
    rcases mem_insert.1 hx with e | hm
    · exact absurd (e ▸ h.anchor _) hxL
    · exact hm
  · intro hx
    obtain ⟨b, _, rfl⟩ := mem_map.1 hx
    exact mem_sdiff.2 ⟨mem_insert_of_mem hx, h.W_out b⟩

theorem Wl_ne (i : Fin 3) : h.Wl i ≠ L := by
  obtain ⟨i', ne⟩ := exists_ne3 i
  intro e
  have hw := h.Wl_W (i := i) ne
  rw [e] at hw
  exact h.W_out i' hw

theorem Wl_anc (i : Fin 3) : h.Wl i ∈ Anc F L := by
  refine mem_filter.2 ⟨h.wl i, h.Wl_ne i, not_disjoint_iff.2 ⟨_, h.Wl_A i, h.anchor _⟩, ?_⟩
  rw [h.Wl_proj]
  simp

theorem Wl_inter {i : Fin 3} {a : P} (ha : a ∈ h.Wl i) (haL : a ∈ L) : a = h.A (wSlot i) := by
  rcases mem_insert.1 ha with e | hm
  · exact e
  · obtain ⟨b, _, rfl⟩ := mem_map.1 hm
    exact absurd haL (h.W_out b)

/-! ### De projectie (claude-c9-projectie) -/

theorem proj : (∀ i j, ∃ N ∈ Anc F L, N \ L = {h.W i, h.T j}) ∧ Disjoint M L :=
  EFL13C9Proj.nine_anchored_and_T_free h.g h.hL h.hM h.x0 h.W h.T h.outside h.x0W h.x0T
    h.apart h.hMT h.kappa0 h.Wl h.Wl_anc h.Wl_proj
    (fun i a haL ha => by rw [h.Wl_inter ha haL]; exact h.wlClass i) h.nine h.big

noncomputable def C (i j : Fin 3) : Line := (h.proj.1 i j).choose
theorem C_anc (i j : Fin 3) : h.C i j ∈ Anc F L := (h.proj.1 i j).choose_spec.1
theorem C_proj (i j : Fin 3) : h.C i j \ L = {h.W i, h.T j} := (h.proj.1 i j).choose_spec.2
theorem C_mem (i j : Fin 3) : h.C i j ∈ F := (mem_filter.1 (h.C_anc i j)).1
theorem C_W (i j : Fin 3) : h.W i ∈ h.C i j := by
  have hm : h.W i ∈ h.C i j \ L := by rw [h.C_proj]; simp
  exact (mem_sdiff.1 hm).1
theorem C_T (i j : Fin 3) : h.T j ∈ h.C i j := by
  have hm : h.T j ∈ h.C i j \ L := by rw [h.C_proj]; simp
  exact (mem_sdiff.1 hm).1
theorem C_ne (i j : Fin 3) : h.C i j ≠ L := by
  intro e
  have hw := h.C_W i j
  rw [e] at hw
  exact h.W_out i hw

theorem C_anchor (i j : Fin 3) : ∃ a, h.A a ∈ h.C i j := by
  obtain ⟨x, hxC, hxL⟩ := not_disjoint_iff.1 (mem_filter.1 (h.C_anc i j)).2.2.1
  obtain ⟨a, rfl⟩ := h.allAnchors x hxL
  exact ⟨a, hxC⟩

/-- Het ankerslot van de verankerde lijn door `W i` en `T j` (oorspronkelijke nummering). -/
noncomputable def S (i j : Fin 3) : Slot := (h.C_anchor i j).choose
theorem S_mem (i j : Fin 3) : h.A (h.S i j) ∈ h.C i j := (h.C_anchor i j).choose_spec

theorem anchor_eq {N : Line} (hN : N ∈ F) (ne : N ≠ L) {a b : Slot} (ha : h.A a ∈ N)
    (hb : h.A b ∈ N) : a = b :=
  h.A.injective (card_le_one.1 (meet_le h.g h.hL hN ne) _ (mem_inter.2 ⟨ha, h.anchor a⟩) _
    (mem_inter.2 ⟨hb, h.anchor b⟩))

theorem C_eq (i j : Fin 3) : h.C i j = {h.A (h.S i j), h.W i, h.T j} := by
  ext x
  constructor
  · intro hx
    by_cases hxL : x ∈ L
    · obtain ⟨b, rfl⟩ := h.allAnchors x hxL
      rw [h.anchor_eq (h.C_mem i j) (h.C_ne i j) hx (h.S_mem i j)]
      simp
    · have hm : x ∈ h.C i j \ L := mem_sdiff.2 ⟨hx, hxL⟩
      rw [h.C_proj] at hm
      exact mem_insert_of_mem hm
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [h.S_mem i j, h.C_W i j, h.C_T i j]

theorem T_in_M (j : Fin 3) : h.T j ∈ M := by
  have hm : h.T j ∈ M \ L := by rw [h.hMT]; simp
  exact (mem_sdiff.1 hm).1

theorem M_eq : M = univ.map h.T := by
  rw [← h.hMT, sdiff_eq_self_of_disjoint h.proj.2]

theorem x0_not_anc {N : Line} (hN : N ∈ Anc F L) : h.x0 ∉ N := fun hx =>
  (mem_filter.1 hN).2.2.1 (mem_filter.1 (h.kappa0 N (anc_subset_hp hN) hx).1).2

/-- De verankerde lijnen zijn precies de drie W-paarlijnen en de negen W×T-lijnen. -/
theorem anc_class {N : Line} (hN : N ∈ Anc F L) :
    (∃ i, N = h.Wl i) ∨ ∃ i j, N = h.C i j := by
  obtain ⟨hF, -, hmeet, h2⟩ := mem_filter.1 hN
  obtain ⟨y, z, yN, yL, zN, zL, yz⟩ := EFL13C9Proj.two_outside h2
  have x0N := h.x0_not_anc hN
  rcases (h.outside y).1 yL with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact absurd yN x0N
  · rcases (h.outside z).1 zL with rfl | ⟨i', rfl⟩ | ⟨j, rfl⟩
    · exact absurd zN x0N
    · have ii' : i ≠ i' := fun e => yz (by rw [e])
      obtain ⟨t, ti, ti'⟩ := third i i' ii'
      exact Or.inl ⟨t, h.g.eq hF (h.Wl_mem t) yz yN zN (h.Wl_W (Ne.symm ti))
        (h.Wl_W (Ne.symm ti'))⟩
    · exact Or.inr ⟨i, j, h.g.eq hF (h.C_mem i j) yz yN zN (h.C_W i j) (h.C_T i j)⟩
  · rcases (h.outside z).1 zL with rfl | ⟨i, rfl⟩ | ⟨j', rfl⟩
    · exact absurd zN x0N
    · exact Or.inr ⟨i, j, h.g.eq hF (h.C_mem i j) yz yN zN (h.C_T i j) (h.C_W i j)⟩
    · exfalso
      have e := h.g.eq hF h.hM yz yN zN (h.T_in_M j) (h.T_in_M j')
      apply hmeet
      rw [e]
      exact h.proj.2

theorem x0_pair {z : P} (hz : z ∉ L) (ne : z ≠ h.x0) : ({h.x0, z} : Line) ∈ F := by
  obtain ⟨N, hN, hx, hzN⟩ := h.g.complete h.x0 z ne.symm
  have sub : ({h.x0, z} : Line) ⊆ N := by
    intro y hy
    rcases mem_insert.1 hy with e | e
    · rw [e]; exact hx
    · rw [mem_singleton.1 e]; exact hzN
  have subL : ({h.x0, z} : Line) ⊆ N \ L := by
    intro y hy
    rcases mem_insert.1 hy with e | e
    · rw [e]; exact mem_sdiff.2 ⟨hx, h.x0_out⟩
    · rw [mem_singleton.1 e]; exact mem_sdiff.2 ⟨hzN, hz⟩
  have two : 2 ≤ (N \ L).card := by
    have := card_le_card subL
    rwa [card_pair ne.symm] at this
  have hp : N ∈ Hp F L := mem_filter.2 ⟨hN, Or.inr two⟩
  have c2 := (h.kappa0 N hp hx).2
  have e := eq_of_subset_of_card_le sub (by rw [c2, card_pair ne.symm])
  rw [e]
  exact hN

theorem pair_or_anc {z : P} (hz : z ∉ L) (b : Slot) :
    ({z, h.A b} : Line) ∈ F ∨ ∃ N ∈ Anc F L, z ∈ N ∧ h.A b ∈ N := by
  have ne : z ≠ h.A b := fun e => hz (e ▸ h.anchor b)
  obtain ⟨N, hN, hzN, hbN⟩ := h.g.complete z (h.A b) ne
  have neL : N ≠ L := fun e => hz (e ▸ hzN)
  by_cases two : 2 ≤ (N \ L).card
  · exact Or.inr ⟨N, mem_filter.2 ⟨hN, neL, not_disjoint_iff.2 ⟨_, hbN, h.anchor b⟩, two⟩,
      hzN, hbN⟩
  · left
    have split := EFL13C9Proj.card_split h.g h.hL hN neL
    have sub : ({z, h.A b} : Line) ⊆ N := by
      intro y hy
      rcases mem_insert.1 hy with e | e
      · rw [e]; exact hzN
      · rw [mem_singleton.1 e]; exact hbN
    have e := eq_of_subset_of_card_le sub (by rw [card_pair ne]; omega)
    rw [e]
    exact hN

/-! ### Rij- en kolomvoorwaarden in de oorspronkelijke nummering -/

theorem S_row_inj (i : Fin 3) : Function.Injective (h.S i) := by
  intro j j' e
  have hA : h.A (h.S i j) ∈ h.C i j' := by rw [e]; exact h.S_mem i j'
  have e2 := h.g.eq (h.C_mem i j) (h.C_mem i j') (h.A_ne (h.W_out i)) (h.S_mem i j)
    (h.C_W i j) hA (h.C_W i j')
  have hm : h.T j' ∈ h.C i j \ L := mem_sdiff.2 ⟨by rw [e2]; exact h.C_T i j', h.T_out j'⟩
  rw [h.C_proj] at hm
  rcases mem_insert.1 hm with e3 | e3
  · exact absurd e3.symm (h.apart i j')
  · exact (h.T.injective (mem_singleton.1 e3)).symm

theorem S_col_inj (j : Fin 3) : Function.Injective (fun i => h.S i j) := by
  intro i i' e
  have hA : h.A (h.S i j) ∈ h.C i' j := by
    show h.A ((fun i => h.S i j) i) ∈ h.C i' j
    rw [e]; exact h.S_mem i' j
  have e2 := h.g.eq (h.C_mem i j) (h.C_mem i' j) (h.A_ne (h.T_out j)) (h.S_mem i j)
    (h.C_T i j) hA (h.C_T i' j)
  have hm : h.W i' ∈ h.C i j \ L := mem_sdiff.2 ⟨by rw [e2]; exact h.C_W i' j, h.W_out i'⟩
  rw [h.C_proj] at hm
  rcases mem_insert.1 hm with e3 | e3
  · exact (h.W.injective e3).symm
  · exact absurd (mem_singleton.1 e3) (h.apart i' j)

theorem S_ok (i j : Fin 3) : h.S i j = wSlot i ∨ 3 ≤ (h.S i j).val := by
  by_contra hc
  push Not at hc
  obtain ⟨hne, hlt⟩ := hc
  let i' : Fin 3 := ⟨(h.S i j).val, hlt⟩
  have hi' : wSlot i' = h.S i j := Fin.ext rfl
  have ii' : i ≠ i' := fun e => hne (by rw [← hi', e])
  have hA : h.A (wSlot i') ∈ h.C i j := by rw [hi']; exact h.S_mem i j
  have e2 := h.g.eq (h.C_mem i j) (h.Wl_mem i') (h.A_ne (h.W_out i)) hA (h.C_W i j)
    (h.Wl_A i') (h.Wl_W ii')
  have hm : h.T j ∈ h.Wl i' \ L := mem_sdiff.2 ⟨by rw [← e2]; exact h.C_T i j, h.T_out j⟩
  rw [h.Wl_proj] at hm
  obtain ⟨b, _, hb⟩ := mem_map.1 hm
  exact h.apart b j hb

/-! ### De genormaliseerde sleutel -/

/-- Slot van het W×T-paar (i, j) na hernummering: kolom `j` is `T (p j)`, slots via `q`. -/
noncomputable def kap (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) (i j : Fin 3) : Slot :=
  q (h.S i (p j))

theorem rowOk (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) (hq : ∀ i, q (wSlot i) = wSlot i)
    (i j : Fin 3) : h.kap p q i j = wSlot i ∨ 3 ≤ (h.kap p q i j).val := by
  rcases h.S_ok i (p j) with e | e
  · left; simp only [kap]; rw [e, hq]
  · right; exact big_of_fix q hq e

theorem rowInj (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) (i : Fin 3) :
    Function.Injective (h.kap p q i) :=
  fun _ _ e => p.injective (h.S_row_inj i (q.injective e))

theorem colInj (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) (j : Fin 3) :
    Function.Injective (fun i => h.kap p q i j) :=
  fun _ _ e => h.S_col_inj (p j) (q.injective e)

/-- u = 0: elk vrij slot komt in de sleutel voor. -/
theorem used_slot (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot)
    (hq : ∀ i, q (wSlot i) = wSlot i) (a : Slot) (ha : 3 ≤ a.val) :
    ∃ i j, h.kap p q i j = a := by
  have hb : 3 ≤ (q.symm a).val := big_of_fix q.symm (fix_symm q hq) ha
  obtain ⟨N, hN, hbN⟩ := h.used (h.A (q.symm a)) (h.anchor _)
  rcases h.anc_class hN with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · exfalso
    have e := congrArg Fin.val (h.A.injective (h.Wl_inter hbN (h.anchor _)))
    simp only [wSlot] at e
    have := i.isLt
    omega
  · have e := h.anchor_eq (h.C_mem i j) (h.C_ne i j) hbN (h.S_mem i j)
    refine ⟨i, p.symm j, ?_⟩
    simp only [kap, Equiv.apply_symm_apply]
    rw [← e]
    simp

theorem domain (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot)
    (hq : ∀ i, q (wSlot i) = wSlot i) (front0 : slotRow (h.kap p q 0) ∈ front) :
    Domain (keyOf (h.kap p q)) := by
  unfold Domain
  refine ⟨front0, legal_row 0 (h.rowInj p q 0) (h.rowOk p q hq 0),
    legal_row 1 (h.rowInj p q 1) (h.rowOk p q hq 1),
    legal_row 2 (h.rowInj p q 2) (h.rowOk p q hq 2), ?_, ?_⟩
  · intro c hc
    simp only [columns, keyOf, slotRow, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact nodup3 (h.colInj p q 0)
    · exact nodup3 (h.colInj p q 1)
    · exact nodup3 (h.colInj p q 2)
  · intro a ha
    have h3 : 3 ≤ a.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    obtain ⟨i, j, e⟩ := h.used_slot p q hq a h3
    rw [← e]
    exact mem_rows _ i j

/-! ### De hernummering van de dertien punten -/

/-- Label van `geometry` ↦ oorspronkelijk punt. -/
def lab (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) (x : Fin 13) : P :=
  if x.val = 0 then h.x0
  else if h1 : x.val < 4 then h.W ⟨x.val - 1, by omega⟩
  else if h2 : x.val < 7 then h.T (p ⟨x.val - 4, by omega⟩)
  else h.A (q.symm ⟨x.val - 7, by have := x.isLt; omega⟩)

variable (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot)

theorem lab_x0 : h.lab p q x0p = h.x0 := by simp [lab, x0p]

theorem lab_w (i : Fin 3) : h.lab p q (wp i) = h.W i := by
  have hi := i.isLt
  unfold lab
  split_ifs with h0 h1 h2
  · exfalso; simp only [wp] at h0; omega
  · congr 1; exact Fin.ext (by simp [wp])
  · exfalso; simp only [wp] at h1; omega
  · exfalso; simp only [wp] at h1; omega

theorem lab_t (j : Fin 3) : h.lab p q (tp j) = h.T (p j) := by
  have hj := j.isLt
  unfold lab
  split_ifs with h0 h1 h2
  · exfalso; simp only [tp] at h0; omega
  · exfalso; simp only [tp] at h1; omega
  · congr 2; exact Fin.ext (by simp [tp])
  · exfalso; simp only [tp] at h2; omega

theorem lab_a (a : Slot) : h.lab p q (ap a) = h.A (q.symm a) := by
  have ha := a.isLt
  unfold lab
  split_ifs with h0 h1 h2
  · exfalso; simp only [ap] at h0; omega
  · exfalso; simp only [ap] at h1; omega
  · exfalso; simp only [ap] at h2; omega
  · congr 2; exact Fin.ext (by simp [ap])

theorem lab_surj : Function.Surjective (h.lab p q) := by
  intro y
  by_cases hy : y ∈ L
  · obtain ⟨a, rfl⟩ := h.allAnchors y hy
    exact ⟨ap (q a), by rw [h.lab_a]; simp⟩
  · rcases (h.outside y).1 hy with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨x0p, h.lab_x0 p q⟩
    · exact ⟨wp i, h.lab_w p q i⟩
    · exact ⟨tp (p.symm j), by rw [h.lab_t]; simp⟩

theorem lab_bij : Function.Bijective (h.lab p q) :=
  ⟨Finite.injective_iff_surjective.mpr (h.lab_surj p q), h.lab_surj p q⟩

/-- De hernummering: label van `geometry` ↦ oorspronkelijk punt. -/
noncomputable def sigma : Equiv.Perm (Fin 13) := Equiv.ofBijective _ (h.lab_bij p q)

theorem lab_out {z : Fin 13} (hz : z ∈ outPts) : h.lab p q z ∉ L := by
  rcases outPts_cases hz with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [h.lab_x0]; exact h.x0_out
  · rw [h.lab_w]; exact h.W_out i
  · rw [h.lab_t]; exact h.T_out _

theorem lab_eq_w {z : Fin 13} (hz : z ∈ outPts) {i : Fin 3} (e : h.lab p q z = h.W i) :
    z = wp i := by
  rcases outPts_cases hz with rfl | ⟨i', rfl⟩ | ⟨j, rfl⟩
  · rw [h.lab_x0] at e; exact absurd e (h.x0W i)
  · rw [h.lab_w] at e; rw [h.W.injective e]
  · rw [h.lab_t] at e; exact absurd e.symm (h.apart i _)

theorem lab_eq_t {z : Fin 13} (hz : z ∈ outPts) {j : Fin 3} (e : h.lab p q z = h.T j) :
    z = tp (p.symm j) := by
  rcases outPts_cases hz with rfl | ⟨i, rfl⟩ | ⟨j', rfl⟩
  · rw [h.lab_x0] at e; exact absurd e (h.x0T j)
  · rw [h.lab_w] at e; exact absurd e (h.apart i j)
  · rw [h.lab_t] at e; rw [← h.T.injective e]; simp

/-- Elke structurele lijn van `geometry`, teruggetrokken naar de oorspronkelijke punten, ligt in F. -/
theorem pts_in (hq : ∀ i, q (wSlot i) = wSlot i) {l : List (Fin 13)}
    (hl : l ∈ ptsOf (h.kap p q)) : (l.map (h.lab p q)).toFinset ∈ F := by
  unfold ptsOf at hl
  rcases List.mem_append.1 hl with hl | hE
  · rcases List.mem_append.1 hl with hl | hD
    · rcases List.mem_append.1 hl with hl | hC
      · rcases List.mem_append.1 hl with hA | hB
        · rcases List.mem_cons.1 hA with rfl | hA
          · -- de lijn L
            have key : (((List.finRange 6).map ap).map (h.lab p q)).toFinset = L := by
              ext y
              simp only [List.mem_toFinset, List.map_map, List.mem_map, List.mem_finRange,
                true_and, Function.comp_apply, h.lab_a]
              constructor
              · rintro ⟨a, rfl⟩; exact h.anchor _
              · intro hy
                obtain ⟨b, rfl⟩ := h.allAnchors y hy
                exact ⟨q b, by simp⟩
            rw [key]; exact h.hL
          · rcases List.mem_cons.1 hA with rfl | hA
            · -- de T-lijn M
              have key : (((List.finRange 3).map tp).map (h.lab p q)).toFinset =
                  univ.map h.T := by
                ext y
                simp only [List.mem_toFinset, List.map_map, List.mem_map, List.mem_finRange,
                  true_and, Function.comp_apply, h.lab_t, mem_map, mem_univ]
                constructor
                · rintro ⟨a, rfl⟩; exact ⟨p a, rfl⟩
                · rintro ⟨a, rfl⟩; exact ⟨p.symm a, by simp⟩
              rw [key, ← h.M_eq]; exact h.hM
            · simp at hA
        · -- de zes Out-paren door x0
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hB
          have key : ([x0p, z].map (h.lab p q)).toFinset = {h.x0, h.lab p q z} := by
            simp [h.lab_x0]
          rw [key]
          rcases List.mem_append.1 hz with hz | hz <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
          · rw [h.lab_w]; exact h.x0_pair (h.W_out i) (h.x0W i).symm
          · rw [h.lab_t]; exact h.x0_pair (h.T_out _) (h.x0T _).symm
      · -- de drie W-paarlijnen
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
        have key : ((ap (wSlot i) :: wpair i).map (h.lab p q)).toFinset = h.Wl i := by
          ext y
          simp only [List.map_cons, List.toFinset_cons, mem_insert, List.mem_toFinset, wpair,
            List.map_map, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            Function.comp_apply, h.lab_a, h.lab_w, fix_symm q hq, Wl, mem_map, mem_erase,
            mem_univ, and_true, bne_iff_ne, ne_eq]
        rw [key]; exact h.Wl_mem i
    · -- de negen W×T-lijnen
      obtain ⟨i, -, hD⟩ := List.mem_flatMap.1 hD
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hD
      have key : ([ap (h.kap p q i j), wp i, tp j].map (h.lab p q)).toFinset = h.C i (p j) := by
        rw [h.C_eq]
        simp [kap, h.lab_a, h.lab_w, h.lab_t]
      rw [key]; exact h.C_mem i (p j)
  · -- de achttien overige kruisparen
    obtain ⟨a, -, hE⟩ := List.mem_flatMap.1 hE
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hE
    obtain ⟨hz, hc⟩ := List.mem_filter.1 hz
    have hc' : coveredB (h.kap p q) a z = false := by simpa using hc
    have key : ([z, ap a].map (h.lab p q)).toFinset = {h.lab p q z, h.A (q.symm a)} := by
      simp [h.lab_a]
    rw [key]
    have hzL := h.lab_out p q hz
    rcases h.pair_or_anc hzL (q.symm a) with hin | ⟨N, hN, hzN, haN⟩
    · exact hin
    · exfalso
      rcases h.anc_class hN with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
      · have e1 := h.A.injective (h.Wl_inter haN (h.anchor _))
        have ea : wSlot i = a := by rw [← hq i, ← e1]; simp
        have hzW : h.lab p q z ∈ h.Wl i \ L := mem_sdiff.2 ⟨hzN, hzL⟩
        rw [h.Wl_proj] at hzW
        obtain ⟨i', hi', hzi⟩ := mem_map.1 hzW
        have hzw : z = wp i' := h.lab_eq_w p q hz hzi.symm
        rw [covered_w ea (by rw [hzw]; exact mem_wpair (mem_erase.1 hi').1)] at hc'
        simp at hc'
      · have e1 := h.anchor_eq (h.C_mem i j) (h.C_ne i j) haN (h.S_mem i j)
        have ea : h.kap p q i (p.symm j) = a := by simp [kap, ← e1]
        have hzC : h.lab p q z ∈ h.C i j \ L := mem_sdiff.2 ⟨hzN, hzL⟩
        rw [h.C_proj] at hzC
        have hz2 : z = wp i ∨ z = tp (p.symm j) := by
          rcases mem_insert.1 hzC with e | e
          · exact Or.inl (h.lab_eq_w p q hz e)
          · exact Or.inr (h.lab_eq_t p q hz (mem_singleton.1 e))
        rw [covered_c ea hz2] at hc'
        simp at hc'

end C9Hyp

/-! ## De brug en de kleurstelling -/

theorem erase1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
theorem erase2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide

/-- **Brug.** Onder de c9-hypothesen is F, na hernummering van de dertien punten, exact de
door een sleutel uit het genormaliseerde domein gereconstrueerde familie. -/
theorem c9_bridge {F : Finset Line} {L M : Line} (h : C9Hyp F L M) :
    ∃ (k : Key) (σ : Equiv.Perm (Fin 13)),
      Domain k ∧ F = EFL13RankSixCatalogue.permFamily σ (geometry k) := by
  have wPair1 : ({h.A 1, h.W 0, h.W 2} : Line) ∈ F := by
    have t := h.wl 1
    rw [erase1, map_insert, map_singleton] at t
    exact t
  have wPair2 : ({h.A 2, h.W 0, h.W 1} : Line) ∈ F := by
    have t := h.wl 2
    rw [erase2, map_insert, map_singleton] at t
    exact t
  obtain ⟨p, q, s, fix, hs, hfront⟩ := normalized_first_row_of_space h.g h.A h.W h.T h.anchor
    h.allAnchors h.W_out h.T_out h.apart wPair1 wPair2 (fun j => h.C 0 j) (fun j => h.C_anc 0 j)
    (fun j => h.C_proj 0 j)
  have hsk : s = h.kap p q 0 := by
    funext j
    have e := h.anchor_eq (h.C_mem 0 (p j)) (h.C_ne 0 (p j)) (hs j) (h.S_mem 0 (p j))
    simp only [C9Hyp.kap]
    rw [← e]
    simp
  have hDom := h.domain p q fix (hsk ▸ hfront)
  have hk := keyCheck_of_domain hDom
  refine ⟨keyOf (h.kap p q), h.sigma p q, hDom, ?_⟩
  apply sub_eq h.g
  · intro N hN
    obtain ⟨N0, hN0, rfl⟩ := mem_image.1 hN
    obtain ⟨l, hl, rfl⟩ := geometry_pts hk hN0
    rw [kfun_keyOf] at hl
    have e : l.toFinset.map (h.sigma p q).toEmbedding = (l.map (h.lab p q)).toFinset := by
      ext y
      simp only [mem_map, List.mem_toFinset, List.mem_map, Equiv.toEmbedding_apply]
      exact Iff.rfl
    rw [e]
    exact h.pts_in p q fix hl
  · intro x y xy
    obtain ⟨N0, hN0, hx, hy⟩ := geometry_cover hk ((h.sigma p q).symm x) ((h.sigma p q).symm y)
      ((h.sigma p q).symm.injective.ne xy)
    exact ⟨N0.map (h.sigma p q).toEmbedding, mem_image.2 ⟨N0, hN0, rfl⟩,
      mem_map.2 ⟨_, hx, by simp⟩, mem_map.2 ⟨_, hy, by simp⟩⟩

/-- **Kleurstelling.** Elke c9-configuratie (in de vorm `C9Hyp`) is met 13 kleuren te kleuren. -/
theorem c9_colorable {F : Finset Line} {L M : Line} (h : C9Hyp F L M) :
    EFL13Completion.Colorable F := by
  obtain ⟨k, σ, hk, e⟩ := c9_bridge h
  rw [e]
  exact EFL13RankSixCatalogue.colorable_permFamily σ (normalized_c9_colorable hk)

/-! ## Zonder vooraf gekozen ankernummering

`C9Raw` vervangt de opsomming `A` door de W-paarlijnen zelf en `|L| = 6`. De ankernummering
met de W-paarlijnen in slots 0, 1, 2 wordt hieronder geconstrueerd. -/

structure C9Raw (F : Finset Line) (L M : Line) where
  g : Space F
  hL : L ∈ F
  hM : M ∈ F
  card6 : L.card = 6
  x0 : P
  W : Fin 3 ↪ P
  T : Fin 3 ↪ P
  outside : ∀ z, z ∉ L ↔ (z = x0 ∨ (∃ i, z = W i) ∨ ∃ j, z = T j)
  x0W : ∀ i, x0 ≠ W i
  x0T : ∀ j, x0 ≠ T j
  apart : ∀ i j, W i ≠ T j
  hMT : M \ L = univ.map T
  kappa0 : ∀ N ∈ Hp F L, x0 ∈ N → N ∈ Out F L ∧ N.card = 2
  Wl : Fin 3 → Line
  wlAnc : ∀ i, Wl i ∈ Anc F L
  wlProj : ∀ i, Wl i \ L = (univ.erase i).map W
  wlClass : ∀ i, ∀ a ∈ L, a ∈ Wl i → a ∉ M
  nine : EFL13C9Proj.nPrime F L M = 9
  big : 37 ≤ F.card
  used : ∀ x ∈ L, ∃ N ∈ Anc F L, x ∈ N

namespace C9Raw

variable {F : Finset Line} {L M : Line} (r : C9Raw F L M)

theorem anchor_ex (i : Fin 3) : ∃ a ∈ L, a ∈ r.Wl i := by
  obtain ⟨x, hx, hxL⟩ := not_disjoint_iff.1 (mem_filter.1 (r.wlAnc i)).2.2.1
  exact ⟨x, hxL, hx⟩

noncomputable def a (i : Fin 3) : P := (r.anchor_ex i).choose
theorem a_L (i : Fin 3) : r.a i ∈ L := (r.anchor_ex i).choose_spec.1
theorem a_W (i : Fin 3) : r.a i ∈ r.Wl i := (r.anchor_ex i).choose_spec.2

theorem W_out (i : Fin 3) : r.W i ∉ L := (r.outside _).2 (Or.inr (Or.inl ⟨i, rfl⟩))

theorem Wl_W {i t : Fin 3} (ne : t ≠ i) : r.W t ∈ r.Wl i := by
  have hm : r.W t ∈ r.Wl i \ L := by
    rw [r.wlProj]; exact mem_map_of_mem _ (mem_erase.2 ⟨ne, mem_univ _⟩)
  exact (mem_sdiff.1 hm).1

theorem Wl_eq (i : Fin 3) : r.Wl i = insert (r.a i) ((univ.erase i).map r.W) := by
  have hF := (mem_filter.1 (r.wlAnc i)).1
  have ne := (mem_filter.1 (r.wlAnc i)).2.1
  ext x
  constructor
  · intro hx
    by_cases hxL : x ∈ L
    · have := card_le_one.1 (meet_le r.g r.hL hF ne) _ (mem_inter.2 ⟨hx, hxL⟩) _
        (mem_inter.2 ⟨r.a_W i, r.a_L i⟩)
      rw [this]; exact mem_insert_self _ _
    · have hm : x ∈ r.Wl i \ L := mem_sdiff.2 ⟨hx, hxL⟩
      rw [r.wlProj] at hm
      exact mem_insert_of_mem hm
  · intro hx
    rcases mem_insert.1 hx with e | hm
    · rw [e]; exact r.a_W i
    · obtain ⟨t, ht, rfl⟩ := mem_map.1 hm
      exact r.Wl_W (mem_erase.1 ht).1

theorem a_inj : Function.Injective r.a := by
  intro i i' e
  by_contra ne
  obtain ⟨t, ti, ti'⟩ := third i i' ne
  have hA : r.a i ∈ r.Wl i' := by rw [e]; exact r.a_W i'
  have hne : r.a i ≠ r.W t := fun h => r.W_out t (h ▸ r.a_L i)
  have eq := r.g.eq (mem_filter.1 (r.wlAnc i)).1 (mem_filter.1 (r.wlAnc i')).1 hne
    (r.a_W i) (r.Wl_W ti) hA (r.Wl_W ti')
  have hm : r.W i' ∈ r.Wl i \ L := by
    rw [r.wlProj]; exact mem_map_of_mem _ (mem_erase.2 ⟨Ne.symm ne, mem_univ _⟩)
  rw [eq, r.wlProj] at hm
  obtain ⟨b, hb, he⟩ := mem_map.1 hm
  exact (mem_erase.1 hb).1 (r.W.injective he)

/-- De drie overige ankers. -/
noncomputable def R : Finset P := L \ univ.image r.a

theorem R_card : r.R.card = 3 := by
  have sub : univ.image r.a ⊆ L := by
    intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact r.a_L i
  rw [R, card_sdiff_of_subset sub, card_image_of_injective _ r.a_inj, r.card6]
  simp

noncomputable def e : Fin 3 ≃ r.R := (r.R.equivFinOfCardEq r.R_card).symm

noncomputable def Afun (x : Fin 6) : P :=
  if hx : x.val < 3 then r.a ⟨x.val, hx⟩ else (r.e ⟨x.val - 3, by omega⟩).val

theorem e_mem (y : Fin 3) : (r.e y).val ∈ L := (mem_sdiff.1 (r.e y).property).1

theorem e_not (y : Fin 3) (i : Fin 3) : (r.e y).val ≠ r.a i := fun h =>
  (mem_sdiff.1 (r.e y).property).2 (h ▸ mem_image_of_mem _ (mem_univ i))

theorem Afun_inj : Function.Injective r.Afun := by
  intro x y hxy
  unfold Afun at hxy
  split_ifs at hxy with hx hy hy
  · exact Fin.ext (by simpa using r.a_inj hxy)
  · exact absurd hxy.symm (r.e_not _ _)
  · exact absurd hxy (r.e_not _ _)
  · have := r.e.injective (Subtype.ext hxy)
    have := congrArg Fin.val this
    simp at this
    exact Fin.ext (by omega)

noncomputable def A : Fin 6 ↪ P := ⟨r.Afun, r.Afun_inj⟩

theorem A_w (i : Fin 3) : r.A (wSlot i) = r.a i := by
  show r.Afun (wSlot i) = r.a i
  unfold Afun
  split_ifs with hx
  · rfl
  · exact absurd (by simp [wSlot] : (wSlot i).val < 3) hx

theorem A_L (x : Fin 6) : r.A x ∈ L := by
  show r.Afun x ∈ L
  unfold Afun
  split_ifs
  · exact r.a_L _
  · exact r.e_mem _

theorem A_all (x : P) (hx : x ∈ L) : ∃ b, r.A b = x := by
  by_cases hi : x ∈ univ.image r.a
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hi
    exact ⟨wSlot i, r.A_w i⟩
  · obtain ⟨y, hy⟩ := r.e.surjective ⟨x, mem_sdiff.2 ⟨hx, hi⟩⟩
    refine ⟨⟨3 + y.val, by omega⟩, ?_⟩
    show r.Afun _ = x
    have hy' : (⟨3 + y.val - 3, by omega⟩ : Fin 3) = y := Fin.ext (by simp)
    unfold Afun
    split_ifs with h3
    · exfalso; simp at h3
    · simp only [hy', hy]

/-- Uit de ruwe vorm volgt de vorm `C9Hyp` met een geconstrueerde ankernummering. -/
noncomputable def toHyp : C9Hyp F L M where
  g := r.g
  hL := r.hL
  hM := r.hM
  x0 := r.x0
  W := r.W
  T := r.T
  A := r.A
  anchor := r.A_L
  allAnchors := r.A_all
  outside := r.outside
  x0W := r.x0W
  x0T := r.x0T
  apart := r.apart
  hMT := r.hMT
  kappa0 := r.kappa0
  wl := fun i => by rw [r.A_w, ← r.Wl_eq]; exact (mem_filter.1 (r.wlAnc i)).1
  wlClass := fun i => by rw [r.A_w]; exact r.wlClass i _ (r.a_L i) (r.a_W i)
  nine := r.nine
  big := r.big
  used := r.used

end C9Raw

/-- **Kleurstelling, ruwe vorm.** Zonder vooraf gekozen ankernummering. -/
theorem c9_colorable_raw {F : Finset Line} {L M : Line} (r : C9Raw F L M) :
    EFL13Completion.Colorable F :=
  c9_colorable r.toHyp

/-! ## N′ in de vorm van `LLLocalBudget`

`phaseBase F L` is daar per definitie `ph1 F L {L}`. Dus `nPrime F L M` is letterlijk
`((phaseBase F L).filter (Conf M)).card`. -/

theorem nPrime_eq_ph1 (F : Finset Line) (L M : Line) :
    EFL13C9Proj.nPrime F L M = ((ph1 F L {L}).filter (Conf M)).card := by
  unfold EFL13C9Proj.nPrime ph1
  congr 1
  ext N
  simp only [mem_filter, mem_sdiff, mem_singleton]
  tauto


end EFL13C9Aansluiting
