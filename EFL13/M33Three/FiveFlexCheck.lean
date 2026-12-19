module
public import EFL13.M33Three.FiveFlexIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFLOuter8 EFLMask

def colour (c : ℕ) (b : Block) := shade c (mask b)
def cellFree (s : List Nat) (u c : Nat) (z : Entry) : Prop :=
  ∀ x ∈ s, x ≠ u → x.testBit z.1.val → shade c x ≠ z.2
def pick (c x : Nat) (z : Entry) : Prop := ¬ x.testBit z.1.val ∧ shade c x ≠ z.2
def slotOK (s : List Nat) (u c : Nat) {n : ℕ} (T : Fin n → Finset Entry) : Prop :=
  (∀ i, ∀ z ∈ T i, ∀ x ∈ s, x ≠ u → x.testBit z.1.val → shade c x ≠ z.2) ∧
  (∀ i, (T i).card = 3) ∧
  (∀ i, ∀ z ∈ T i, ∀ w ∈ T i, z.1 = w.1 → z = w) ∧
  (∀ i, ∀ z ∈ T i, ∀ w ∈ T i, z.2 = w.2 → z = w) ∧
  (∀ i j, ∀ z ∈ T i, z ∈ T j → i=j) ∧
  (∀ i, ∀ x ∈ s, x ≠ u → (decode 8 x).card = 2 →
    ∃ z ∈ T i, ¬ x.testBit z.1.val ∧ shade c x ≠ z.2)

variable {s : List Nat} {n u c k : ℕ} {v : Pages} {T : Fin n → Finset Entry}
theorem slotOK.sound (b : testBook s (fun _ => []) u c) (h : slotOK s u c T) :
    Slots (sys s) (decode 8 u) (colour c) T := by
  obtain ⟨free,size,pts,sh,sep,serves⟩ := h
  refine ⟨?_,size,pts,sh,sep,?_⟩
  · intro i z hz x hx ne m
    obtain ⟨a,ma,rfl⟩ := inSystem hx
    unfold colour
    rw [mask_decode (n:=8) (b.1 a ma)]
    exact free i z hz a ma (fun e => ne (congrArg (decode 8) e)) (mem_filter.mp m).2
  · intro i x hx two
    obtain ⟨a,ma,rfl⟩ := inSystem hx
    have ne : a ≠ u := by
      intro e
      rw [e,b.2.2.1] at two
      contradiction
    obtain ⟨z,hz,miss,diff⟩ := serves i a ma ne two
    unfold colour
    rw [mask_decode (n:=8) (b.1 a ma)]
    exact ⟨z,hz,fun h => miss (mem_filter.mp h).2,diff⟩

def rowOK (s : List Nat) (c k : ℕ) (v : Pages) : Prop :=
  ∀ a ∈ v, a.2.testBit k → ∀ x ∈ a.1, x ∈ s → ∀ y ∈ a.1, y ∈ s →
    x ≠ y → shade c x ≠ shade c y

theorem page (u c : ℕ) (T : Fin n → Finset Entry)
    (b : testBook s (fun _ => []) u c) (h : slotOK s u c T) (r : rowOK s c k v) :
    Page (sys s) n v k := by
  have empty : sys [] = ∅ := by simp [sys]
  have ok := b.sound
  simp only [empty] at ok
  refine ⟨decode 8 u,colour c,ok,⟨T,h.sound b⟩,?_⟩
  intro a ha bit R valid acc x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := inSystem (valid.1 _ hx).1
  obtain ⟨j,hj,rfl⟩ := inSystem (valid.1 _ hy).1
  have m := acc _ hx
  have q := acc _ hy
  unfold colour
  rw [mask_decode (n:=8) (b.1 _ hi)] at m ⊢
  rw [mask_decode (n:=8) (b.1 _ hj)] at q ⊢
  exact r _ ha bit _ m hi _ q hj (fun e => ne (congrArg (decode 8) e))

theorem below {z m i : ℕ} (bound : z < 2^m) (onBit : z.testBit i) : i < m := by
  by_contra! h
  exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt
    (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h))).symm.trans onBit)

end EFL13M33Three.Vacancy.Flex
