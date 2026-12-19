module
public import EFL13.C9.Domain
public import EFL13.LLBasic
@[expose] public section

namespace EFL13C9
open Finset

def slotRow (s : Fin 3 → Slot) : Row := (s 0,s 1,s 2)

private theorem legal_of_slots {s : Fin 3 → Slot} (inj : Function.Injective s)
    (allowed : ∀ j, s j = 0 ∨ 3 ≤ (s j).val) : legal 0 (slotRow s) := by
  have n01 : s 0 ≠ s 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (inj he)
  have n02 : s 0 ≠ s 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (inj he)
  have n12 : s 1 ≠ s 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (inj he)
  constructor
  · intro a ha
    simp only [slotRow, rowList, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact allowed _
  · simp [slotRow, rowList, n01, n02, n12]

/-- At the first W-point the three projected W×T lines have distinct
slots. The two W-pairs through that point occupy slots 1 and 2, which
therefore cannot occur in this row. -/
theorem first_slots_of_space {F : Finset LL.Line} {L : LL.Line}
    (g : LL.Space F) (A : Fin 6 ↪ LL.P) (W T : Fin 3 ↪ LL.P)
    (anchor : ∀ a, A a ∈ L) (allAnchors : ∀ x ∈ L, ∃ a, A a = x)
    (wOut : ∀ i, W i ∉ L) (tOut : ∀ j, T j ∉ L) (apart : ∀ i j, W i ≠ T j)
    (wPair1 : ({A 1,W 0,W 2} : LL.Line) ∈ F)
    (wPair2 : ({A 2,W 0,W 1} : LL.Line) ∈ F)
    (C : Fin 3 → LL.Line) (anc : ∀ j, C j ∈ LL.Anc F L)
    (proj : ∀ j, C j \ L = {W 0,T j}) :
    ∃ s : Fin 3 → Slot, (∀ j, A (s j) ∈ C j) ∧
      Function.Injective s ∧ legal 0 (slotRow s) := by
  have onSpace (j : Fin 3) : C j ∈ F := (mem_filter.mp (anc j)).1
  have wMem (j : Fin 3) : W 0 ∈ C j :=
    (mem_sdiff.mp (show W 0 ∈ C j \ L by rw [proj]; simp)).1
  have tMem (j : Fin 3) : T j ∈ C j :=
    (mem_sdiff.mp (show T j ∈ C j \ L by rw [proj]; simp)).1
  have chooseAnchor (j : Fin 3) : ∃ a, A a ∈ C j := by
    have meet := (mem_filter.mp (anc j)).2.2.1
    rw [disjoint_left] at meet
    push Not at meet
    obtain ⟨x,hxC,hxL⟩ := meet
    obtain ⟨a,rfl⟩ := allAnchors x hxL
    exact ⟨a,hxC⟩
  choose s hs using chooseAnchor
  have separate (a : Slot) : A a ≠ W 0 := fun he => wOut 0 (he ▸ anchor a)
  have inj : Function.Injective s := by
    intro i j he
    have eq := g.eq (onSpace i) (onSpace j) (separate (s i))
      (hs i) (wMem i) (he ▸ hs j) (wMem j)
    have ht : T j ∈ C i \ L := mem_sdiff.mpr ⟨eq ▸ tMem j, tOut j⟩
    rw [proj] at ht
    rcases mem_insert.mp ht with eh | eh
    · exact (apart 0 j eh.symm).elim
    · exact (T.injective (mem_singleton.mp eh)).symm
  have forbid (b : Slot) (v : Fin 3) (hB : ({A b,W 0,W v} : LL.Line) ∈ F)
      (j : Fin 3) : s j ≠ b := by
    intro he
    have hAB : A b ∈ ({A b,W 0,W v} : LL.Line) := by simp
    have hWB : W 0 ∈ ({A b,W 0,W v} : LL.Line) := by simp
    have eq := g.eq (onSpace j) hB (separate b)
      (he ▸ hs j) (wMem j) hAB hWB
    have ht : T j ∈ ({A b,W 0,W v} : LL.Line) := eq ▸ tMem j
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with e | e | e
    · exact tOut j (e ▸ anchor b)
    · exact apart 0 j e.symm
    · exact apart v j e.symm
  refine ⟨s,hs,inj,legal_of_slots inj (fun j => ?_)⟩
  by_cases zero : s j = 0
  · exact Or.inl zero
  · right
    have n0 : (s j).val ≠ 0 := fun e => zero (Fin.ext e)
    have n1 : (s j).val ≠ 1 := fun e => forbid 1 2 wPair1 j (Fin.ext e)
    have n2 : (s j).val ≠ 2 := fun e => forbid 2 1 wPair2 j (Fin.ext e)
    omega

private def reorderThree {α : Type} [DecidableEq α] (a b c : α) : List (Equiv.Perm α) :=
  [Equiv.refl _, Equiv.swap a b, Equiv.swap a c, Equiv.swap b c,
    (Equiv.swap a b).trans (Equiv.swap b c), (Equiv.swap b c).trans (Equiv.swap a b)]

namespace EflAux0001
def entry (r : Row) (i : Fin 3) : Slot := (rowList r).get i

end EflAux0001
open EflAux0001 (entry)
def wSlot (i : Fin 3) : Slot := ⟨i.val, by omega⟩

namespace EflAux0001
def normal (r : Row) (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) : Row :=
  slotRow (fun j => q (entry r (p j)))

end EflAux0001
open EflAux0001 (normal)
private def normalCheck (r : Row) (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) : Bool :=
  (List.finRange 3).all (fun i => q (wSlot i) == wSlot i) && decide (normal r p q ∈ front)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem normalized_rows : (candidateRows 0).all (fun r =>
    (reorderThree (0 : Fin 3) 1 2).any (fun p =>
      (reorderThree (3 : Slot) 4 5).any (normalCheck r p))) = true := by decide +kernel

/-- Only the order of the three T-points and the labels of the three
free anchor slots change. Slots of all W-pairs remain fixed. -/
theorem normalize_first_row {r : Row} (h : legal 0 r) :
    ∃ (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot),
      (∀ i : Fin 3, q (wSlot i) = wSlot i) ∧ normal r p q ∈ front := by
  have hr := List.all_eq_true.mp normalized_rows r (mem_candidates.mpr h)
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hr
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp hp
  obtain ⟨fix, ok⟩ := Bool.and_eq_true_iff.mp hq
  exact ⟨p,q,fun i => beq_iff_eq.mp (List.all_eq_true.mp fix i (List.mem_finRange i)),
    of_decide_eq_true ok⟩

private theorem entry_slotRow (s : Fin 3 → Slot) (i : Fin 3) : entry (slotRow s) i = s i := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with h | h | h
  · have e : i = 0 := Fin.ext h
    subst i
    rfl
  · have e : i = 1 := Fin.ext h
    subst i
    rfl
  · have e : i = 2 := Fin.ext h
    subst i
    rfl

/-- A geometric c9 first row, in the new order of T and with the new
anchor labels. The actual anchor in the j-th reordered cross-line is
A(q⁻¹(s(j))); all W-pair anchor names are unchanged. -/
theorem normalized_first_row_of_space {F : Finset LL.Line} {L : LL.Line}
    (g : LL.Space F) (A : Fin 6 ↪ LL.P) (W T : Fin 3 ↪ LL.P)
    (anchor : ∀ a, A a ∈ L) (allAnchors : ∀ x ∈ L, ∃ a, A a = x)
    (wOut : ∀ i, W i ∉ L) (tOut : ∀ j, T j ∉ L) (apart : ∀ i j, W i ≠ T j)
    (wPair1 : ({A 1,W 0,W 2} : LL.Line) ∈ F)
    (wPair2 : ({A 2,W 0,W 1} : LL.Line) ∈ F)
    (C : Fin 3 → LL.Line) (anc : ∀ j, C j ∈ LL.Anc F L)
    (proj : ∀ j, C j \ L = {W 0,T j}) :
    ∃ (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm Slot) (s : Fin 3 → Slot),
      (∀ i : Fin 3, q (wSlot i) = wSlot i) ∧
      (∀ j, A (q.symm (s j)) ∈ C (p j)) ∧ slotRow s ∈ front := by
  obtain ⟨s,hs,_,legal⟩ :=
    first_slots_of_space g A W T anchor allAnchors wOut tOut apart wPair1 wPair2 C anc proj
  obtain ⟨p,q,fix,row⟩ := normalize_first_row legal
  exact ⟨p,q,fun j => q (s (p j)),fix,fun j => by simpa using hs (p j),
    by simpa [normal, entry_slotRow] using row⟩


end EFL13C9
