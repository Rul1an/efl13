module
public import EFL13.MaskBridge
public import EFL13.Root022
@[expose] public section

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

theorem short_of_card {n : ℕ} (a : Finset (Fin n)) (hc : a.card = 2 ∨ a.card = 3) :
    EFLTree.Short n (mask a) := by
  rcases hc with h | h
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    simpa [mask, hij] using sum2_short i.isLt j.isLt (fun e => hij (Fin.ext e))
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp h
    simpa [mask, hij, hik, hjk, add_assoc] using
      sum3_short i.isLt j.isLt k.isLt (fun e => hij (Fin.ext e))
        (fun e => hik (Fin.ext e)) (fun e => hjk (Fin.ext e))

namespace Root022

def five : Finset (Fin 13) := {0,1,2,3,4}
def four : Finset (Fin 13) := {5,6,7,8}

def requiredLines : Finset (Finset (Fin 13)) :=
  {five, four, {9,11,12}, {4,9,10}, {3,8,9}, {2,7,9}, {1,6,9}, {0,5,9}}

private theorem required_match :
    EFLTree.Mixed022.mandatory.toFinset = requiredLines.image mask := by decide +kernel
private theorem five_mask : mask five = 31 := by decide +kernel
private theorem four_mask : mask four = 480 := by decide +kernel

/-- All input hypotheses are stated on point sets, with the anchors and six incident triples
given by their actual points. This theorem covers the entire mixed root 022. -/
theorem colourable (F : Finset (Finset (Fin 13)))
    (linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (required : requiredLines ⊆ F)
    (sizes : ∀ a ∈ F, a = five ∨ a = four ∨ a.card = 2 ∨ a.card = 3) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  apply pullback
  apply EFLTree.Mixed022.root022 (encoded F) (encoded_linear linear)
  · intro m hm
    have mem : m ∈ requiredLines.image mask := required_match ▸ List.mem_toFinset.mpr hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp mem
    exact ⟨a, required ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    rcases sizes a ha with rfl | rfl | h
    · exact Or.inl five_mask
    · exact Or.inr (Or.inl four_mask)
    · exact Or.inr (Or.inr (short_of_card a h))

/-- The palette and quantifiers in the conclusion agree with the existing dual interface. -/
theorem dual_conclusion (F : Finset (Finset (Fin 13)))
    (linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (required : requiredLines ⊆ F)
    (sizes : ∀ a ∈ F, a = five ∨ a = four ∨ a.card = 2 ∨ a.card = 3) :
    ∃ c : Finset (Fin 13) → ℕ, (∀ a ∈ F, c a < 13) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  obtain ⟨c,h⟩ := colourable F linear required sizes
  exact ⟨fun a => (c a).val, fun a _ => (c a).isLt,
          fun a ha b hb hn hi he => h a ha b hb hn hi (Fin.ext he)⟩

end Root022
end EFLMask

