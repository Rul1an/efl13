module
public import EFL13.MaskBridge
@[expose] public section

-- Reuse the short-mask proof from EFL13.Finset022 without importing its
-- unrelated Root022 checked certificate.
namespace EFLMask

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

private theorem short_of_card {n : ℕ} (a : Finset (Fin n)) (hc : a.card = 2 ∨ a.card = 3) :
    EFLTree.Short n (mask a) := by
  rcases hc with h | h
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    simpa [mask, hij] using sum2_short i.isLt j.isLt (fun e => hij (Fin.ext e))
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp h
    simpa [mask, hij, hik, hjk, add_assoc] using
      sum3_short i.isLt j.isLt k.isLt (fun e => hij (Fin.ext e))
        (fun e => hik (Fin.ext e)) (fun e => hjk (Fin.ext e))

end EFLMask

namespace EFLTwoFivesTwoQuads
open EFLTree EFLMask Finset

abbrev Core := List Nat

def rootActive (core : Core) : List Nat :=
  restrictBy 13 core (core ++ shortMasks 13)

def leafCheck (active : List Nat) (classes : List (List Nat)) : Bool :=
  decide (classes.length ≤ 13) &&
  active.all (fun a => classes.any (·.contains a)) &&
  classes.all (fun group => group.all (fun a => group.all (fun b =>
    a == b || overlap 13 a b != 1)))

private theorem checked_leaf {F : Nat → Prop} (lin : EFLTree.Linear 13 F)
    {active : List Nat} (cover : ∀ a, F a → a ∈ active)
    {classes} (h : leafCheck active classes = true) : Colourable 13 13 F := by
  classical
  simp only [leafCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hlt,ha⟩,hc⟩ := h
  have bound : classes.length ≤ 13 := of_decide_eq_true hlt
  have ex (a : Nat) (hm : F a) : ∃ i : Fin classes.length, a ∈ classes[i] := by
    obtain ⟨g,hg,hag⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha a (cover a hm))
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨i,hi⟩,eq.symm ▸ (List.contains_iff_mem.mp hag)⟩
  let c (a : Nat) : Fin 13 :=
    if h : F a then ⟨(ex a h).choose.val, ((ex a h).choose.isLt.trans_le bound)⟩ else 0
  refine ⟨c,?_⟩
  intro a b fa fb ne meet eq
  have idx : (ex a fa).choose = (ex b fb).choose := by
    apply Fin.ext
    simpa [c,fa,fb] using congrArg Fin.val eq
  have ac := (ex a fa).choose_spec
  have bc := (ex b fb).choose_spec
  rw [← idx] at bc
  have hL := List.all_eq_true.mp hc _ (List.getElem_mem (ex a fa).choose.isLt)
  have conflict := List.all_eq_true.mp (List.all_eq_true.mp hL _ ac) _ bc
  have inter : overlap 13 a b = 1 := by have := lin a b fa fb ne; omega
  simp [ne,inter] at conflict

/-- Certificate tree with explicit colour classes at the leaves. -/
inductive Tree where
  | leaf (classes : List (List Nat))
  | split (pivot : Nat) (yes no : Tree)

def accepted (active : List Nat) : Tree → Bool
  | .leaf p => leafCheck active p
  | .split pivot yes no =>
      accepted (active.filter (keepWith 13 pivot)) yes &&
      accepted (active.filter (fun m => m != pivot)) no

theorem accepted_sound {F : Nat → Prop} (lin : EFLTree.Linear 13 F) (t : Tree) :
    ∀ active, (∀ a, F a → a ∈ active) → accepted active t = true → Colourable 13 13 F := by
  induction t with
  | leaf classes =>
    intro active cover ok
    exact checked_leaf lin cover ok
  | split pivot yes no iy ineg =>
    intro active cover ok
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : F pivot
    · refine iy _ ?_ hy
      intro a ha
      apply List.mem_filter.mpr
      refine ⟨cover a ha,?_⟩
      by_cases eq : pivot = a
      · simp [keepWith,eq]
      · simp [keepWith,lin _ _ h ha eq]
    · apply ineg _ ?_ hn
      intro a ha
      exact List.mem_filter.mpr ⟨cover a ha, by simp [show a ≠ pivot from fun eq => h (eq ▸ ha)]⟩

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
    exact List.mem_append_right _ (mem_shortMasks (EFLMask.short_of_card L (by omega)))

end EFLTwoFivesTwoQuads
