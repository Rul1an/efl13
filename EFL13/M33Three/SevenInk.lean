module
public import EFL13.M33Three.SevenBits
public import EFL13.M33Three.SevenPhysical
public import EFL13.M33Three.ExtraPaletteMany
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular Finset
open TenSlots NineMatch ExtraPalette
abbrev Edge := Nat × Nat
def idx (e : Edge) := 12 * e.1 + e.2
structure Ink where
  word : Nat
  spare : Nat

def pick (w : Ink) (e : Edge) (used free : Nat) :=
  let c := raw w.word (idx e)
  if used.testBit c then free else c

def fits (w : Ink) : Pairing → Nat → Nat → Bool
  | [],_,_ => true
  | e::es,used,free =>
    let k := pick w e used free
    decide (k < 13) && !used.testBit k &&
      fits w es (used ||| (1 <<< k)) (if k == free then free+1 else free)

def Offered (b : List Entry) (w : Ink) (e : Edge) :=
  ∀ c : Fin 13, c.val = raw w.word (idx e) ∨ w.spare ≤ c.val →
    ExtraPalette.allowed b (wordMask 12 e) c = true

theorem assign (b : List Entry) (w : Ink) (p : Pairing) (used free : Nat)
    (lo : w.spare ≤ free) (off : ∀ e ∈ p, Offered b w e)
    (ok : fits w p used free = true) :
    ∃ rows : List Entry, rows.map Prod.fst = fanMasks 12 p ∧
      (∀ r ∈ rows, ExtraPalette.allowed b r.1 r.2 = true) ∧
      (∀ r ∈ rows, used.testBit r.2.val = false) ∧
      (∀ r ∈ rows, ∀ t ∈ rows, r.2 = t.2 → r.1 = t.1) := by
  induction p generalizing used free with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons e es ih =>
    let k := pick w e used free
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨lt,clear⟩,rest⟩ := ok
    let row : Entry := (wordMask 12 e,⟨k,lt⟩)
    have offer : ExtraPalette.allowed b row.1 row.2 = true := by
      apply off e List.mem_cons_self
      change pick w e used free = _ ∨ w.spare ≤ pick w e used free
      by_cases h : used.testBit (raw w.word (idx e)) = true <;> simp [pick,h,lo]
    have low : w.spare ≤ (if k == free then free+1 else free) := by split <;> omega
    obtain ⟨rs,eq,avail,avoid,same⟩ := ih (used ||| (1 <<< k)) _ low
      (fun t ht => off t (List.mem_cons_of_mem _ ht)) rest
    have sep (t) (ht : t ∈ rs) : used.testBit t.2.val = false ∧ t.2 ≠ row.2 := by
      have h := avoid t ht
      simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h
      exact ⟨h.1,fun v => h.2 (by rw [v])⟩
    refine ⟨row::rs,?_,?_,?_,?_⟩
    · simp [eq,fanMasks,row]
    · exact List.forall_mem_cons.mpr ⟨offer,avail⟩
    · exact List.forall_mem_cons.mpr ⟨clear,fun t ht => (sep t ht).1⟩
    intro r hr t ht hit
    rcases List.mem_cons.mp hr with rfl|hr <;> rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    · exact ((sep _ ht).2 hit.symm).elim
    · exact ((sep _ hr).2 hit).elim
    exact same _ hr _ ht hit

theorem ink_colour {P : Family} (lin : Linear P) (b : List Entry) (w : Ink) (p : Pairing)
    (proper : correct b = true) (sizes : ∀ L ∈ onBook b, 2 ≤ L.card)
    (cover : ∀ L ∈ P, L ∉ decoded (fanMasks 12 p) → L ∈ onBook b)
    (off : ∀ e ∈ p, Offered b w e) (ok : fits w p 0 w.spare = true) : Colorable P := by
  obtain ⟨rs,eq,avail,_,same⟩ := assign b w p 0 _ le_rfl off ok
  apply from_two_books b rs proper _ sizes avail lin
  · rw [onBook,eq]; exact cover
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro t ht
  simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  by_cases h : r.2 = t.2
  · exact Or.inl (Or.inr (same _ hr _ ht h))
  exact Or.inl (Or.inl h)
end EFL13M33Three.Seven
