module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

namespace EFLVenn
open Finset
variable {n k : ℕ} {ι : Type*} [DecidableEq ι]

def count (f : Fin n → ι) (i : ι) : ℕ :=
  (univ.filter fun x => f x = i).card

theorem perm_of_counts (f g : Fin n → ι) (h : ∀ i, count f i = count g i) :
    ∃ e : Equiv.Perm (Fin n), ∀ x, g (e x) = f x := by
  let e (i : ι) : {x // f x = i} ≃ {x // g x = i} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,count] using h i)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem counts_of_perm (f g : Fin n → ι) (e : Equiv.Perm (Fin n))
    (h : ∀ x, g (e x) = f x) (i : ι) : count f i = count g i := by
  let fiber : {x // f x = i} ≃ {x // g x = i} :=
    { toFun := fun x => ⟨e x.val,(h _).trans x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        rw [← h (e.symm y.val),e.apply_symm_apply]
        exact y.property⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [Fintype.card_subtype,count] using Fintype.card_congr fiber

theorem count_on (f : Fin n → ι) (T : Finset ι) (U : Finset (Fin n))
    (agree : ∀ x, f x ∈ T ↔ x ∈ U) : ∑ i ∈ T, count f i = U.card := by
  have eq : univ.filter (fun x => f x ∈ T) = U := by ext x; simpa using agree x
  exact (sum_card_fiberwise_eq_card_filter univ T f).trans (congrArg Finset.card eq)

def kind (A : Fin k → Finset (Fin n)) (x : Fin n) : Finset (Fin k) :=
  univ.filter fun j => x ∈ A j

@[simp] theorem mem_kind (A : Fin k → Finset (Fin n)) (x : Fin n) (j : Fin k) :
    j ∈ kind A x ↔ x ∈ A j := by simp [kind]

def signature (A : Fin k → Finset (Fin n)) := count (kind A)

theorem perm_of_signature (A B : Fin k → Finset (Fin n)) (h : ∀ i, signature A i = signature B i) :
    ∃ e : Equiv.Perm (Fin n), ∀ x, kind B (e x) = kind A x := perm_of_counts _ _ h

theorem mem_of_kind_eq (A B : Fin k → Finset (Fin n)) (x y : Fin n) (h : kind A x = kind B y)
    (j : Fin k) : x ∈ A j ↔ y ∈ B j := by rw [← mem_kind A x j, ← mem_kind B y j, h]

/-- Every prescribed intersection, including the empty intersection of all n points. -/
theorem card_group (A : Fin k → Finset (Fin n)) (S : Finset (Fin k)) :
    ∑ i ∈ univ.filter (fun i : Finset (Fin k) => S ⊆ i), signature A i =
      (univ.filter (fun x : Fin n => ∀ j ∈ S, x ∈ A j)).card := by
  apply count_on
  intro x
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h j hj => (mem_kind A x j).mp (h hj),
         fun h j hj => (mem_kind A x j).mpr (h j hj)⟩

end EFLVenn

namespace EFLFour
open Finset
abbrev Point := Fin 13
abbrev Line := Finset Point

def lines (A B C D : Line) (j : Fin 4) : Line :=
  if j = 0 then A else if j = 1 then B else if j = 2 then C else D

def maskCode (mask : Finset (Fin 4)) : Fin 16 :=
  (if 0 ∈ mask then 1 else 0) + (if 1 ∈ mask then 2 else 0) +
  (if 2 ∈ mask then 4 else 0) + (if 3 ∈ mask then 8 else 0)

def hasBit (i : Fin 16) (j : Fin 4) : Prop := i.val / (2 ^ j.val) % 2 = 1

instance (i : Fin 16) (j : Fin 4) : Decidable (hasBit i j) :=
  inferInstanceAs (Decidable (_ = _))

theorem decode_maskCode : ∀ (mask : Finset (Fin 4)) (j : Fin 4), hasBit (maskCode mask) j ↔ j ∈ mask := by
  decide

def kind (A B C D : Line) (x : Point) : Fin 16 := maskCode (EFLVenn.kind (lines A B C D) x)

def signature (A B C D : Line) := EFLVenn.count (kind A B C D)

@[simp] theorem bit_kind (A B C D : Line) (x : Point) (j : Fin 4) :
    hasBit (kind A B C D x) j ↔ x ∈ lines A B C D j :=
  (decode_maskCode _ _).trans (EFLVenn.mem_kind _ _ _)

theorem perm_of_signature (A B C D A' B' C' D' : Line)
    (h : ∀ i, signature A B C D i = signature A' B' C' D' i) :
    ∃ e : Equiv.Perm Point, ∀ x, kind A' B' C' D' (e x) = kind A B C D x :=
  EFLVenn.perm_of_counts _ _ h

theorem signature_of_perm (A B C D A' B' C' D' : Line) (e : Equiv.Perm Point)
    (h : ∀ x, kind A' B' C' D' (e x) = kind A B C D x) (i : Fin 16) :
    signature A B C D i = signature A' B' C' D' i := EFLVenn.counts_of_perm _ _ e h i

theorem mem_of_kind_eq (A B C D A' B' C' D' : Line) (x y : Point)
    (h : kind A B C D x = kind A' B' C' D' y) :
    (x ∈ A ↔ y ∈ A') ∧ (x ∈ B ↔ y ∈ B') ∧ (x ∈ C ↔ y ∈ C') ∧ (x ∈ D ↔ y ∈ D') := by
  have H (j : Fin 4) : x ∈ lines A B C D j ↔ y ∈ lines A' B' C' D' j := by
    rw [← bit_kind, ← bit_kind, h]
  exact ⟨H 0,H 1,H 2,H 3⟩

theorem total (A B C D : Line) : (∑ i, signature A B C D i) = 13 := by
  calc _ = (univ : Line).card := EFLVenn.count_on _ _ _ (by simp)
       _ = 13 := by simp

theorem card_line (A B C D : Line) (j : Fin 4) :
    ∑ i ∈ univ.filter (fun i => hasBit i j), signature A B C D i = (lines A B C D j).card := by
  apply EFLVenn.count_on
  simp

theorem card_pair (A B C D : Line) (j k : Fin 4) :
    ∑ i ∈ univ.filter (fun i => hasBit i j ∧ hasBit i k), signature A B C D i =
      (lines A B C D j ∩ lines A B C D k).card := by
  apply EFLVenn.count_on
  simp

end EFLFour

