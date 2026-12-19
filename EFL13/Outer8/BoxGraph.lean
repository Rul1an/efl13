module
public import EFL13.Outer8.FreeCover
public import EFL13.Outer8.PrunedKeys
@[expose] public section
namespace EFLOuter8
open Finset EFLMask
theorem one_quad_box {n : Nat × List Nat} (hn : n ∈ lowSpaces) {q : Nat}
    (mq : q ∈ n.2) (sz : (decode 8 q).card = 4) (good : CoverNode n.2 n.2 0 []) : EFLOuter8Keys.KeyOK n := by
  apply key_of_canonical hn
  intro k valid g pending
  have own := raw_owner hn k g
  have lim := limits hn k _ (EFLOuter8Keys.base_mem _ _) own pending
  exact good k ⟨unmarked_large lim mq sz,fun m hm j hj => disjoint_digits (bounded n hn) g own hm hj⟩
    (by simp [Fits]) valid g

def options (s : List Nat) := s.filter (fun m => 3 ≤ (decode 8 m).card)
theorem free_box {n : Nat × List Nat} (hn : n ∈ lowSpaces) (existsBlock : ∃ m, m ∈ options n.2)
    (good : ∀ except ∈ options n.2, EFLFreeBox.CoverNode except n.2 n.2 0 []) : EFLOuter8Keys.KeyOK n := by
  apply key_of_canonical hn
  intro k valid g pending
  have own := raw_owner hn k g
  have lim := limits hn k _ (EFLOuter8Keys.base_mem _ _) own pending
  have four (m) (hm : m ∈ n.2) (large : 3 ≤ (decode 8 m).card) (ne : k m ≠ 0) : weight m (k m) = 4 := by
    have le := lim.size m hm
    simp [weight,ne] at le ⊢
    omega
  have choose : ∃ except ∈ options n.2, ∀ m ∈ n.2, m ≠ except → 3 ≤ (decode 8 m).card → k m = 0 := by
    by_cases some : ∃ m ∈ n.2, 3 ≤ (decode 8 m).card ∧ k m ≠ 0
    · obtain ⟨e,he,big,ne⟩ := some
      refine ⟨e,List.mem_filter.mpr ⟨he,by simpa using big⟩,?_⟩
      intro m hm diff large
      by_contra nz
      exact diff (lim.quads _ hm _ he (four m hm large nz) (four e he big ne))
    · obtain ⟨e,he⟩ := existsBlock
      exact ⟨e,he,fun m hm _ large => by by_contra ne;exact some ⟨m,hm,large,ne⟩⟩
  obtain ⟨e,he,fix⟩ := choose
  exact good e he k ⟨fix,fun m hm j hj => disjoint_digits (bounded n hn) g own hm hj⟩ (by simp [Fits]) valid g
end EFLOuter8
