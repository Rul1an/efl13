module
public import EFL13.LLDemand
@[expose] public section

/-!
# Assembly for a seven-point line

`assemble`: colour `L` and a matching `M0` of outside lines covering every demand point with
colour `0`, give a set `K` of precoloured lines fixed nonzero colours `κ` that meet every demand
of size two, colour the remaining precoloured lines greedily, and extend across the cross pairs.
-/

open Finset

namespace LL

variable {F : Finset Line} {L : Line}

theorem assemble (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6)
    (M0 : Finset Line) (hM0 : M0 ⊆ Out F L) (hm : IsMatch M0)
    (cover : ∀ x ∈ D0 F L, ∃ N ∈ M0, x ∈ N)
    (K : Finset Line) (κ : Line → Fin 13)
    (K1 : K ⊆ (Hp F L).erase L) (K1' : Disjoint K M0)
    (K2 : ∀ M ∈ K, κ M ≠ 0)
    (K3 : ∀ M ∈ K, ∀ N ∈ K, Conf M N → κ M ≠ κ N)
    (K4 : ∀ a ∈ L, ∀ x ∉ L, ({a, x} : Line) ∈ F → 7 ≤ r F L a + o F L x →
      ∃ M ∈ K, ∃ N ∈ K, a ∈ M ∧ x ∈ N ∧ κ M = κ N) :
    ∃ c : ↥F → Fin 13, ∀ M N, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N := by
  classical
  have seven : L.card = 7 := by
    have := card_sdiff_of_subset (subset_univ L)
    rw [card_univ, Fintype.card_fin, six] at this
    have := card_le_univ L
    simp only [Fintype.card_fin] at this
    omega
  have Lne : L.Nonempty := card_pos.1 (by omega)
  have outne : ∀ N ∈ Out F L, N ≠ L := fun N hN e => by
    obtain ⟨p, hp⟩ := Lne
    exact disjoint_left.1 (mem_filter.1 hN).2 (e ▸ hp) hp
  let f : Line → Fin 13 := fun M => if M ∈ M0 then 0 else κ M
  have hpal : (univ.erase (0 : Fin 13)).card = 12 := by simp
  obtain ⟨c, hfix, hpal', hprop⟩ := greedy ((Hp F L).erase L) (M0 ∪ K) f (univ.erase 0)
    (fun M hM _ => by have := conflicts_le g hL six hM; omega)
    (by
      intro M _ N _ hM hN hc
      rcases mem_union.1 hM with a | a <;> rcases mem_union.1 hN with b | b
      · exact absurd (hm M a N b hc.1) hc.2
      · have nb : N ∉ M0 := fun h => disjoint_left.1 K1' b h
        simp only [f, a, nb, ↓reduceIte]
        exact (K2 N b).symm
      · have na : M ∉ M0 := fun h => disjoint_left.1 K1' a h
        simp only [f, na, b, ↓reduceIte]
        exact K2 M a
      · have na : M ∉ M0 := fun h => disjoint_left.1 K1' a h
        have nb : N ∉ M0 := fun h => disjoint_left.1 K1' b h
        simp only [f, na, nb, ↓reduceIte]
        exact K3 M a N b hc)
  let c0 : Line → Fin 13 := fun M => if M = L then 0 else c M
  have nonzero : ∀ N ∈ (Hp F L).erase L, N ∉ M0 → c0 N ≠ 0 := by
    intro N hN n0
    have ne := (mem_erase.1 hN).1
    simp only [c0, ne, ↓reduceIte]
    by_cases hK : N ∈ K
    · rw [hfix N (mem_union_right _ hK)]
      simp only [f, n0, ↓reduceIte]
      exact K2 N hK
    · exact (mem_erase.1 (hpal' N hN (fun h => (mem_union.1 h).elim n0 hK))).1
  have zeroM0 : ∀ N ∈ M0, c0 N = 0 := by
    intro N hN
    have ne := outne N (hM0 hN)
    simp only [c0, ne, ↓reduceIte]
    rw [hfix N (mem_union_left _ hN)]
    simp only [f, hN, ↓reduceIte]
  have kappa : ∀ M ∈ K, c0 M = κ M := by
    intro M hM
    have ne := (mem_erase.1 (K1 hM)).1
    have n0 : M ∉ M0 := fun h => disjoint_left.1 K1' hM h
    simp only [c0, ne, ↓reduceIte]
    rw [hfix M (mem_union_right _ hM)]
    simp only [f, n0, ↓reduceIte]
  have meetL : ∀ N ∈ Hp F L, N ≠ L → ¬ Disjoint L N → N ∉ M0 := by
    intro N _ _ hd hN
    exact hd (mem_filter.1 (hM0 hN)).2.symm
  apply extend_long g hL (by omega) c0
  · intro M hM N hN ne hd
    by_cases a : M = L
    · subst a
      have nN : N ≠ M := Ne.symm ne
      have := nonzero N (mem_erase.2 ⟨nN, hN⟩) (meetL N hN nN hd)
      simp only [c0, ↓reduceIte]
      exact this.symm
    by_cases b : N = L
    · subst b
      have := nonzero M (mem_erase.2 ⟨a, hM⟩) (meetL M hM a (fun h => hd h.symm))
      simp only [c0, ↓reduceIte]
      exact this
    simp only [c0, a, b, ↓reduceIte]
    exact hprop M (mem_erase.2 ⟨a, hM⟩) N (mem_erase.2 ⟨b, hN⟩) ⟨ne, hd⟩
  · intro a ha x hx hp
    have r2 := r_le_two g six ha hx hp
    have o5 := o_le_five g six hx
    have zero_a : (0 : Fin 13) ∈ cols F L c0 a :=
      mem_image.2 ⟨L, mem_thru.2 ⟨mem_filter.2 ⟨hL, Or.inl rfl⟩, ha⟩, by simp [c0]⟩
    by_cases h6 : 6 ≤ r F L a + o F L x
    · obtain ⟨N, hN, xN⟩ := cover x (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hx⟩, a, ha, hp, h6⟩)
      have zero_x : (0 : Fin 13) ∈ cols F L c0 x :=
        mem_image.2 ⟨N, mem_thru.2 ⟨out_subset_hp g (hM0 hN), xN⟩, zeroM0 N hN⟩
      by_cases h7 : 7 ≤ r F L a + o F L x
      · obtain ⟨M, hM, N', hN', aM, xN', eq⟩ := K4 a ha x hx hp h7
        have k_a : κ M ∈ cols F L c0 a :=
          mem_image.2 ⟨M, mem_thru.2 ⟨(mem_erase.1 (K1 hM)).2, aM⟩, kappa M hM⟩
        have k_x : κ M ∈ cols F L c0 x :=
          mem_image.2 ⟨N', mem_thru.2 ⟨(mem_erase.1 (K1 hN')).2, xN'⟩, (kappa N' hN').trans eq.symm⟩
        have sub : ({0, κ M} : Finset (Fin 13)) ⊆ cols F L c0 a ∩ cols F L c0 x := by
          intro z hz
          rcases mem_insert.1 hz with hz | hz
          · rw [hz]; exact mem_inter.2 ⟨zero_a, zero_x⟩
          · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨k_a, k_x⟩
        have := card_le_card sub
        rw [card_pair (K2 M hM).symm] at this
        omega
      · have := card_pos.2 ⟨0, mem_inter.2 ⟨zero_a, zero_x⟩⟩
        omega
    · omega

end LL

