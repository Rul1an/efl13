module
public import EFL13.M33Three.Tri344Hall
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
variable {f g : Paint} {x y z w p : Fin 13} {s : Finset (Fin 4)}

theorem third {C : Line} (sc : C.card = 4) (hf : Function.Injective f)
    (hg : Function.Injective g) (yw : y ≠ w) (fw : f 0 ≠ w) (gw : g 0 ≠ w) :
    ∃ h : Paint, Row C h ∧ (∀ i, h i ≠ f i ∧ h i ≠ g i) ∧ h 0 ≠ y ∧ h 1 ≠ w := by
  let L := fun i => C \ ban f g y w i
  have hall (s : Finset (Fin 4)) : s.card ≤ (s.biUnion L).card := by
    let B := C \ s.biUnion L
    have le : C.card ≤ B.card + (s.biUnion L).card := card_le_card_sdiff_add_card
    have all (p) (hp : p ∈ B) (i) (hi : i ∈ s) : p ∈ ban f g y w i := by
      obtain ⟨pc,out⟩ := mem_sdiff.mp hp
      by_contra n
      exact out (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨pc,n⟩⟩)
    by_cases large : 3 ≤ s.card
    · have h (p) (hp : p ∈ B) := common3 hf hg yw fw gw large (all p hp)
      have bound : B.card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        have := h u hu
        have := h v hv
        grind
      have u := card_le_univ s
      rw [Fintype.card_fin] at u
      by_cases full : s.card = 4
      · have zero : 0 ∈ s := by
          rw [eq_of_subset_of_card_le (subset_univ s) (by rw [card_univ,Fintype.card_fin,full])]
          exact mem_univ _
        have empty : B = ∅ := by
          apply eq_empty_of_forall_notMem
          intro p hp
          have py := ((h p hp).resolve_right (fun k => k.1 zero)).2
          have bound := hitsTwo hf hg (s := s.erase 0)
            (fun i hi => all p hp i (mem_of_mem_erase hi)) (.inr (notMem_erase _ _))
            (.inl (by rw [py];exact yw))
          rw [card_erase_of_mem zero] at bound
          omega
        rw [empty,card_empty] at le
        omega
      omega
    by_cases two : 2 ≤ s.card
    · obtain ⟨D,d,sub⟩ := common2 yw fw gw two
      have bound := (card_le_card (show B ⊆ D from fun p hp => sub p (all p hp))).trans d
      omega
    by_cases pos : 0 < s.card
    · obtain ⟨i,hi⟩ := card_pos.mp pos
      have bound := (card_le_card (show B ⊆ ban f g y w i from fun p hp => all p hp i hi)).trans
        (smallBan _ _ _ _ _)
      omega
    omega
  obtain ⟨h,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hall
  have avoid (i) := (mem_sdiff.mp (mem i)).2
  refine ⟨h,⟨inj,fun i => (mem_sdiff.mp (mem i)).1⟩,?_,?_,?_⟩
  · intro i
    exact ⟨fun e => avoid i (mem_insert.mpr (.inl e)),
      fun e => avoid i (mem_insert_of_mem (mem_insert.mpr (.inl e)))⟩
  · intro e
    exact avoid 0 (by simp [ban,e])
  intro e
  exact avoid 1 (by simp [ban,e])
end EFL13M33Three.Tri344
