module
public import EFL13.FourCells
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

namespace EFL68
open Finset

abbrev Point := Fin 13
abbrev Line := Finset Point
abbrev Anchor := Fin 5
abbrev Mask := Fin 32
abbrev Anchors := Anchor → Line

def maskCode (s : Finset Anchor) : Mask :=
  (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 2 else 0) +
  (if 2 ∈ s then 4 else 0) + (if 3 ∈ s then 8 else 0) + (if 4 ∈ s then 16 else 0)

def bit (m : Mask) (j : Anchor) : Bool := m.val / (2 ^ j.val) % 2 == 1

theorem bit_encode : ∀ (s : Finset Anchor) (j : Anchor), bit (maskCode s) j = true ↔ j ∈ s := by
  decide +kernel

def kind (A : Anchors) (p : Point) : Mask := maskCode (EFLVenn.kind A p)

@[simp] theorem bit_kind (A : Anchors) (p : Point) (j : Anchor) :
    bit (kind A p) j = true ↔ p ∈ A j :=
  (bit_encode _ _).trans (EFLVenn.mem_kind _ _ _)

def signature (A : Anchors) := EFLVenn.count (kind A)

def weight (m : Mask) : ℕ := ((List.finRange 5).filter (bit m)).length

def shared (m : Mask) : Bool := decide (2 ≤ weight m)

def single (j : Anchor) : Mask := ⟨2 ^ j.val, by
  have := j.isLt
  have low := Nat.pow_lt_pow_right (by decide : 1 < 2) this
  exact low⟩

private theorem single_bit : ∀ j, bit (single j) j = true := by decide +kernel

private theorem shared_or_single :
    ∀ m j, bit m j = true → shared m = true ∨ m = single j := by decide +kernel

private theorem zero_or_single_or_shared :
    ∀ m : Mask, m = 0 ∨ (∃ j, m = single j) ∨ shared m = true := by decide +kernel

theorem card_weight (m : Mask) : ((univ : Finset Anchor).filter (fun j => bit m j)).card = weight m := by
  revert m
  decide +kernel

theorem share_pair : ∀ m : Mask, shared m = true →
    ∃ j k : Anchor, j ≠ k ∧ bit m j = true ∧ bit m k = true := by decide +kernel

def compatible (m n : Mask) : Bool :=
  ((List.finRange 5).filter (fun j => bit m j && bit n j)).length ≤ 1

theorem incompatible_pair :
    ∀ m n : Mask, compatible m n = false →
    ∃ j k : Anchor, j ≠ k ∧ bit m j = true ∧ bit m k = true ∧
      bit n j = true ∧ bit n k = true := by decide +kernel

def sharedSet (A : Anchors) : Finset Mask :=
  univ.filter fun m => shared m = true ∧ 0 < signature A m

theorem total (A : Anchors) : ∑ m : Mask, signature A m = 13 := by
  calc _ = (univ : Line).card := EFLVenn.count_on _ _ _ (by simp)
       _ = 13 := by simp

theorem card_line (A : Anchors) (j : Anchor) :
    ∑ m ∈ univ.filter (fun m => bit m j), signature A m = (A j).card := by
  apply EFLVenn.count_on
  simp

private theorem cell_subset_pair {A : Anchors} {m : Mask} {j k : Anchor}
    (hj : bit m j = true) (hk : bit m k = true) :
    (univ.filter fun p => kind A p = m) ⊆ A j ∩ A k := by
  intro p hp
  have e := (mem_filter.mp hp).2
  exact mem_inter.mpr ⟨(bit_kind _ _ _).mp (e ▸ hj), (bit_kind _ _ _).mp (e ▸ hk)⟩

abbrev LinearAnchors (A : Anchors) :=
  ∀ j k : Anchor, j ≠ k → (A j ∩ A k).card ≤ 1

theorem shared_count_le {A : Anchors} (h : LinearAnchors A) {m : Mask}
    (hs : shared m = true) : signature A m ≤ 1 := by
  obtain ⟨j,k,ne,hj,hk⟩ := share_pair m hs
  exact (card_le_card (cell_subset_pair (A := A) hj hk)).trans (h j k ne)

theorem sharedSet_compatible {A : Anchors} (h : LinearAnchors A)
    {m n : Mask} (hm : m ∈ sharedSet A) (hn : n ∈ sharedSet A) (ne : m ≠ n) :
    compatible m n = true := by
  cases hc : compatible m n
  case true => rfl
  case false =>
    obtain ⟨j,k,jk,mj,mk,nj,nk⟩ := incompatible_pair _ _ hc
    have mp : 0 < (univ.filter fun p => kind A p = m).card := (mem_filter.mp hm).2.2
    have nq : 0 < (univ.filter fun p => kind A p = n).card := (mem_filter.mp hn).2.2
    obtain ⟨p,hp⟩ := card_pos.mp mp
    obtain ⟨q,hq⟩ := card_pos.mp nq
    have pq : p ≠ q := by
      intro e
      exact ne ((mem_filter.mp hp).2.symm.trans (e ▸ (mem_filter.mp hq).2))
    have low : ({p,q} : Line) ⊆ A j ∩ A k :=
      insert_subset_iff.mpr ⟨cell_subset_pair mj mk hp,
        singleton_subset_iff.mpr (cell_subset_pair nj nk hq)⟩
    have c := card_le_card low
    simp [pq] at c
    have := h j k jk
    omega

theorem equal_signature {A B : Anchors} (size : ∀ j, (A j).card = (B j).card)
    (ha : LinearAnchors A) (hb : LinearAnchors B)
    (support : sharedSet A = sharedSet B) : ∀ m, signature A m = signature B m := by
  have sh (m : Mask) (hm : shared m = true) : signature A m = signature B m := by
    have lower : (0 < signature A m) ↔ (0 < signature B m) := by
      have e : m ∈ sharedSet A ↔ m ∈ sharedSet B := by rw [support]
      simpa [sharedSet,hm] using e
    have la := shared_count_le ha hm
    have lb := shared_count_le hb hm
    omega
  have one (j : Anchor) : signature A (single j) = signature B (single j) := by
    let T := univ.filter (fun m => bit m j)
    have mem : single j ∈ T := by simp [T,single_bit]
    have eq : ∑ m ∈ T.erase (single j), signature A m =
        ∑ m ∈ T.erase (single j), signature B m := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨ne,tm⟩ := mem_erase.mp hm
      exact sh m ((shared_or_single m j (mem_filter.mp tm).2).resolve_right ne)
    have fa := sum_erase_add T (signature A) mem
    have fb := sum_erase_add T (signature B) mem
    have ca := (card_line A j).trans (size j)
    have cb := card_line B j
    change ∑ m ∈ T, signature A m = (B j).card at ca
    change ∑ m ∈ T, signature B m = (B j).card at cb
    omega
  have zero : signature A 0 = signature B 0 := by
    have eq : ∑ m ∈ (univ : Finset Mask).erase 0, signature A m =
        ∑ m ∈ (univ : Finset Mask).erase 0, signature B m := by
      apply sum_congr rfl
      intro m hm
      rcases (zero_or_single_or_shared m).resolve_left (mem_erase.mp hm).1 with ⟨j,rfl⟩ | msh
      · exact one j
      · exact sh m msh
    have fa := sum_erase_add univ (signature A) (mem_univ (0 : Mask))
    have fb := sum_erase_add univ (signature B) (mem_univ (0 : Mask))
    have ca := total A
    have cb := total B
    omega
  intro m
  rcases zero_or_single_or_shared m with rfl | ⟨j,rfl⟩ | hm
  · exact zero
  · exact one j
  · exact sh m hm

end EFL68
