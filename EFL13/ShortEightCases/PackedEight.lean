module
public import EFL13.ShortEightCases.ConcreteSearchEight
@[expose] public section

namespace EFLShortEight
open Finset

def edgeOf (i : Fin 28) : Block := edgeList[i.val]'(by
  have length : edgeList.length = 28 := by decide +kernel
  exact length.symm ▸ i.isLt)

private theorem edge_of_ne {i j : Fin 28} (h : i ≠ j) : edgeOf i ≠ edgeOf j := by
  have check : ∀ i j : Fin 28, i ≠ j → edgeOf i ≠ edgeOf j := by decide +kernel
  exact check i j h

private theorem edgeOf_complete {e : Block} (h : e.card = 2) : ∃ i : Fin 28, edgeOf i = e := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (edgeList_complete h)
  have length : edgeList.length = 28 := by decide +kernel
  exact ⟨⟨i,length ▸ hi⟩,he⟩

def labelSet (m : Nat) : Block := univ.filter (fun i => m.testBit i.val)
def edgeSet (m : Nat) : Edges :=
  ((univ : Finset (Fin 28)).filter (fun i => m.testBit i.val)).image edgeOf

@[simp] theorem mem_labelSet {m : Nat} {i : Label} : i ∈ labelSet m ↔ m.testBit i.val = true := by
  simp [labelSet]

@[simp] theorem mem_edgeSet_at {m : Nat} {i : Fin 28} :
    edgeOf i ∈ edgeSet m ↔ m.testBit i.val = true := by
  have inj : Function.Injective edgeOf := fun _ _ e => by
    by_contra n
    exact edge_of_ne n e
  simp [edgeSet,inj.eq_iff]

theorem packed_subset {a b : Nat} (small : a < 2^28) (h : edgeSet a ⊆ edgeSet b) :
    a &&& b = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases bit : a.testBit i = true
  · have il : i < 28 := by
      by_contra! hi
      have n := Nat.testBit_lt_two_pow (i := i) (x := a)
        (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
      simp [n] at bit
    have ne := mem_edgeSet_at.mp (h ((mem_edgeSet_at (i := ⟨i,il⟩)).mpr bit))
    have nt : b.testBit i = true := ne
    simp [bit,nt]
  · have nt : a.testBit i = false := Bool.eq_false_of_not_eq_true bit
    simp [nt]

theorem packed_remove {a b : Nat} (sub : edgeSet a ⊆ edgeSet b) :
    edgeSet (b ^^^ a) = edgeSet b \ edgeSet a := by
  ext e
  constructor
  · intro h
    obtain ⟨i,im,rfl⟩ := mem_image.mp h
    have t := (mem_filter.mp im).2
    rw [Nat.testBit_xor] at t
    have s : a.testBit i.val = true → b.testBit i.val = true :=
      fun z => mem_edgeSet_at.mp (sub (mem_edgeSet_at.mpr z))
    cases bh : b.testBit i.val <;> cases ah : a.testBit i.val <;> simp_all
  · intro h
    obtain ⟨hb,ha⟩ := mem_sdiff.mp h
    obtain ⟨i,ib,rfl⟩ := mem_image.mp hb
    have tb := (mem_filter.mp ib).2
    have ta : a.testBit i.val ≠ true := fun z => ha (mem_edgeSet_at.mpr z)
    apply mem_edgeSet_at.mpr
    simp [Nat.testBit_xor,tb,Bool.eq_false_of_not_eq_true ta]

def subtractBits (a b : Nat) : Nat := a ^^^ (a &&& b)

@[simp] theorem testBit_subtract (a b i : Nat) :
    (subtractBits a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [subtractBits,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

structure SlotsBits where
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  deriving DecidableEq, Repr

def SlotsBits.dec (s : SlotsBits) (B : Nat) : SlotsBits :=
  ⟨subtractBits s.a1 B ||| (s.a2 &&& B),
    subtractBits s.a2 B ||| (s.a3 &&& B),
    subtractBits s.a3 B ||| (s.a4 &&& B),
    subtractBits s.a4 B⟩

def SlotsBits.value (s : SlotsBits) (i : Label) : Nat :=
  (s.a1.testBit i.val).toNat + (s.a2.testBit i.val).toNat +
  (s.a3.testBit i.val).toNat + (s.a4.testBit i.val).toNat

def SlotsBits.valid (s : SlotsBits) : Prop :=
  ∀ i : Label, (s.a2.testBit i.val = true → s.a1.testBit i.val = true) ∧
    (s.a3.testBit i.val = true → s.a2.testBit i.val = true) ∧
    (s.a4.testBit i.val = true → s.a3.testBit i.val = true)

theorem SlotsBits.dec_valid (s : SlotsBits) (B : Nat) (hs : s.valid) : (s.dec B).valid := by
  intro i
  have h := hs i
  simp only [SlotsBits.dec,Nat.testBit_or,Nat.testBit_and,testBit_subtract]
  by_cases b : B.testBit i.val = true
  · simpa [b] using (show _ ∧ _ from And.intro h.2.1 h.2.2)
  · have hb := Bool.eq_false_of_not_eq_true b
    simpa [hb] using h

theorem SlotsBits.dec_value (s : SlotsBits) (B : Nat) (i : Label) (valid : s.valid) :
    (s.dec B).value i = s.value i - (if i ∈ labelSet B then 1 else 0) := by
  by_cases b : B.testBit i.val = true
  · by_cases s1 : s.a1.testBit i.val = true
    · simp [SlotsBits.dec,SlotsBits.value,b,s1]
      omega
    · have h := valid i
      have s2 := mt h.1 s1
      have s3 := mt h.2.1 s2
      have s4 := mt h.2.2 s3
      simp [SlotsBits.dec,SlotsBits.value,b,Bool.eq_false_of_not_eq_true s1,
        Bool.eq_false_of_not_eq_true s2,Bool.eq_false_of_not_eq_true s3,
        Bool.eq_false_of_not_eq_true s4]
  · have hb := Bool.eq_false_of_not_eq_true b
    simp [SlotsBits.dec,SlotsBits.value,hb]

theorem SlotsBits.fits (s : SlotsBits) (B : Nat) (hb : B < 2^8) (hs : s.valid)
    (positive : ∀ i ∈ labelSet B, 0 < s.value i) : B &&& s.a1 = B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases on : B.testBit i = true
  · have il : i < 8 := by
      by_contra! hi
      have n := Nat.testBit_lt_two_pow (i := i) (x := B)
        (hb.trans_le (Nat.pow_le_pow_right (by decide) hi))
      simp [n] at on
    let j : Label := ⟨i,il⟩
    have h := hs j
    have p := positive j (mem_labelSet.mpr on)
    have one : s.a1.testBit j.val = true := by
      by_contra! z
      have z2 := mt h.1 z
      have z3 := mt h.2.1 z2
      have z4 := mt h.2.2 z3
      simp [SlotsBits.value,Bool.eq_false_of_not_eq_true z,
        Bool.eq_false_of_not_eq_true z2,Bool.eq_false_of_not_eq_true z3,
        Bool.eq_false_of_not_eq_true z4] at p
    have done : s.a1.testBit i = true := one
    simp [on,done]
  · simp [Bool.eq_false_of_not_eq_true on]

structure PackedMove where
  labels : Nat
  edges : Nat
  cost : Nat
  mark : Nat
  deriving Repr

def packedPick (rem : Nat) : Option (Fin 28) :=
  (List.finRange 28).find? (fun i => rem.testBit i.val)

def packedCheck (table : Array (List PackedMove)) (leaf : Nat → Bool) :
    Nat → Nat → SlotsBits → Nat → Nat → Bool
  | 0, rem, _, _, done => if rem = 0 then leaf done else false
  | n+1, rem, slots, room, done =>
    match packedPick rem with
    | none => leaf done
    | some i => table[i.val]!.all fun m =>
        if m.edges &&& rem = m.edges ∧ m.labels &&& slots.a1 = m.labels ∧ m.cost ≤ room then
          packedCheck table leaf n (rem ^^^ m.edges) (slots.dec m.labels) (room-m.cost) (done ||| m.mark)
        else true

def largeSet (n : Nat) : Blocks :=
  ((List.range 256).filterMap (fun b => if n.testBit b then some (labelSet b) else none)).toFinset

theorem largeSet_zero : largeSet 0 = ∅ := by decide +kernel

theorem largeSet_insert (n b : Nat) (hb : b < 256) :
    largeSet (n ||| 2^b) = insert (labelSet b) (largeSet n) := by
  ext B
  simp only [largeSet,List.mem_toFinset,List.mem_filterMap,List.mem_range,Nat.testBit_or,
    Nat.testBit_two_pow,Bool.or_eq_true,mem_insert]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases one : n.testBit j = true
    · exact Or.inr ⟨j,hj,by simpa [one] using h⟩
    · have eq : b = j := by
        by_contra ne
        simp [one,ne] at h
      subst j
      exact Or.inl (by simpa using h.symm)
  · rintro (rfl | ⟨j,hj,h⟩)
    · exact ⟨b,hb,by simp⟩
    · have pos : n.testBit j = true := by
        by_contra neg
        simp [neg] at h
      exact ⟨j,hj,by simpa [pos] using h⟩

end EFLShortEight
