module
public import EFL13.LLExt
@[expose] public section

/-!
# Greedy completion of a precolouring

`greedy`: lines of `T` outside `fixed` with fewer conflicts than palette colours can be coloured
from the palette, keeping the colours of `fixed`. `conflicts_le`: for a line `L` with six outside
points, every precoloured line other than `L` meets at most eleven other such lines.
-/

open Finset

namespace LL

/-- Two lines conflict when they are different and share a point. -/
def Conf (M N : Line) : Prop := M ≠ N ∧ ¬ Disjoint M N

instance : DecidableRel Conf := fun _ _ => by unfold Conf; infer_instance

theorem greedy (T fixed : Finset Line) (f : Line → Fin 13) (pal : Finset (Fin 13))
    (bound : ∀ M ∈ T, M ∉ fixed → (T.filter (Conf M)).card < pal.card)
    (fprop : ∀ M ∈ T, ∀ N ∈ T, M ∈ fixed → N ∈ fixed → Conf M N → f M ≠ f N) :
    ∃ c : Line → Fin 13, (∀ M ∈ fixed, c M = f M) ∧ (∀ M ∈ T, M ∉ fixed → c M ∈ pal) ∧
      ∀ M ∈ T, ∀ N ∈ T, Conf M N → c M ≠ c N := by
  classical
  suffices H : ∀ U : Finset Line, U ⊆ T \ fixed → ∃ c : Line → Fin 13,
      (∀ M ∈ fixed, c M = f M) ∧ (∀ M ∈ U, c M ∈ pal) ∧
      ∀ M ∈ T, ∀ N ∈ T, (M ∈ fixed ∨ M ∈ U) → (N ∈ fixed ∨ N ∈ U) → Conf M N → c M ≠ c N by
    obtain ⟨c, h1, h2, h3⟩ := H (T \ fixed) subset_rfl
    refine ⟨c, h1, fun M hM hf => h2 M (mem_sdiff.2 ⟨hM, hf⟩), fun M hM N hN hc => ?_⟩
    have cover : ∀ K ∈ T, K ∈ fixed ∨ K ∈ T \ fixed := fun K hK => by
      by_cases h : K ∈ fixed
      · exact Or.inl h
      · exact Or.inr (mem_sdiff.2 ⟨hK, h⟩)
    exact h3 M hM N hN (cover M hM) (cover N hN) hc
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨f, fun _ _ => rfl, by simp, ?_⟩
    rintro M hM N hN (hm | hm) (hn | hn) hc
    · exact fprop M hM N hN hm hn hc
    all_goals simp at *
  | insert K U hK ih =>
    intro hsub
    obtain ⟨c, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hsub)
    obtain ⟨hKT, hKf⟩ := mem_sdiff.1 (hsub (mem_insert_self K U))
    have small := bound K hKT hKf
    obtain ⟨d, hd⟩ : (pal \ (T.filter (Conf K)).image c).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff ((T.filter (Conf K)).image c) pal
      have := card_image_le (s := T.filter (Conf K)) (f := c)
      omega
    obtain ⟨dpal, dfree⟩ := mem_sdiff.1 hd
    have away : ∀ N ∈ T, Conf K N → c N ≠ d := fun N hN hc e =>
      dfree (mem_image.2 ⟨N, mem_filter.2 ⟨hN, hc⟩, e⟩)
    have hKne : ∀ M ∈ fixed, M ≠ K := fun M hM e => hKf (e ▸ hM)
    have hKU : ∀ M ∈ U, M ≠ K := fun M hM e => hK (e ▸ hM)
    refine ⟨Function.update c K d, fun M hM => ?_, fun M hM => ?_, ?_⟩
    · rw [Function.update_of_ne (hKne M hM)]; exact h1 M hM
    · rcases mem_insert.1 hM with rfl | hM
      · rw [Function.update_self]; exact dpal
      · rw [Function.update_of_ne (hKU M hM)]; exact h2 M hM
    · intro M hM N hN hm hn hc
      have conf_symm : Conf N M := ⟨hc.1.symm, fun h => hc.2 h.symm⟩
      by_cases eM : M = K <;> by_cases eN : N = K
      · exact absurd (eM.trans eN.symm) hc.1
      · subst eM
        rw [Function.update_self, Function.update_of_ne eN]
        exact (away N hN hc).symm
      · subst eN
        rw [Function.update_self, Function.update_of_ne eM]
        exact away M hM conf_symm
      · rw [Function.update_of_ne eM, Function.update_of_ne eN]
        have hm' : M ∈ fixed ∨ M ∈ U := by
          rcases hm with h | h
          · exact Or.inl h
          · exact Or.inr ((mem_insert.1 h).resolve_left eM)
        have hn' : N ∈ fixed ∨ N ∈ U := by
          rcases hn with h | h
          · exact Or.inl h
          · exact Or.inr ((mem_insert.1 h).resolve_left eN)
        exact h3 M hM N hN hm' hn' hc

theorem six_mul : ∀ s t : ℕ, s + t = 6 → s * t ≤ 9
  | 0, _, _ => by simp
  | 1, _, _ => by omega
  | 2, _, _ => by omega
  | 3, _, _ => by omega
  | 4, _, _ => by omega
  | 5, _, _ => by omega
  | 6, _, _ => by omega
  | _ + 7, _, _ => by omega

variable {F : Finset Line} {L : Line}

/-- With six outside points a precoloured line meets at most eleven other precoloured lines
besides `L`. -/
theorem conflicts_le (g : Space F) (hL : L ∈ F) (six : (univ \ L).card = 6) {M : Line}
    (hM : M ∈ (Hp F L).erase L) : (((Hp F L).erase L).filter (Conf M)).card ≤ 11 := by
  classical
  have inT : ∀ N ∈ (Hp F L).erase L, N ∈ F ∧ N ≠ L ∧ 2 ≤ (N \ L).card := by
    intro N hN
    obtain ⟨ne, hp⟩ := mem_erase.1 hN
    exact ⟨(mem_filter.1 hp).1, ne, ((mem_filter.1 hp).2.resolve_left ne)⟩
  obtain ⟨fM, neM, twoM⟩ := inT M hM
  set C := ((Hp F L).erase L).filter (Conf M)
  set C1 := C.filter (fun N => ¬ Disjoint (M \ L) N)
  set C2 := C.filter (fun N => Disjoint (M \ L) N)
  set R := (univ \ L) \ M
  have hR : R.card + (M \ L).card = 6 := by
    have : (M \ L) ⊆ univ \ L := fun y hy => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hy).2⟩
    have e : R = (univ \ L) \ (M \ L) := by
      ext y; simp only [R, mem_sdiff, mem_univ, true_and]; tauto
    rw [e, card_sdiff_of_subset this, six]
    have := card_le_card this
    omega
  have h1 : C1.card ≤ (M \ L).card * R.card := by
    rw [← card_product]
    apply countVia _ _ (fun N pq => pq.1 ∈ N ∧ pq.2 ∈ N)
    · intro N hN
      obtain ⟨hC, hmeet⟩ := mem_filter.1 hN
      obtain ⟨hNT, hconf⟩ := mem_filter.1 hC
      obtain ⟨fN, -, twoN⟩ := inT N hNT
      obtain ⟨p, pM, pN⟩ := not_disjoint_iff.1 hmeet
      obtain ⟨q, hq, qp⟩ := exists_mem_ne (s := N \ L) (by omega) p
      have qM : q ∉ M := fun qM => hconf.1 (g.eq fM fN qp.symm (mem_sdiff.1 pM).1 qM pN
        (mem_sdiff.1 hq).1)
      exact ⟨(p, q), mem_product.2 ⟨pM, mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _,
        (mem_sdiff.1 hq).2⟩, qM⟩⟩, pN, (mem_sdiff.1 hq).1⟩
    · rintro N hN N' hN' ⟨p, q⟩ hpq ⟨pN, qN⟩ ⟨pN', qN'⟩
      obtain ⟨pM, hq⟩ := mem_product.1 hpq
      have pq : p ≠ q := fun e => (mem_sdiff.1 hq).2 (e ▸ (mem_sdiff.1 pM).1)
      exact g.eq (inT N (mem_filter.1 (mem_filter.1 hN).1).1).1
        (inT N' (mem_filter.1 (mem_filter.1 hN').1).1).1 pq pN qN pN' qN'
  have h2 : 2 * C2.card ≤ R.card := by
    have meetL : ∀ N ∈ C2, ∃ a ∈ L, a ∈ M ∧ a ∈ N := by
      intro N hN
      obtain ⟨hC, hd⟩ := mem_filter.1 hN
      obtain ⟨a, aM, aN⟩ := not_disjoint_iff.1 (mem_filter.1 hC).2.2
      by_cases aL : a ∈ L
      · exact ⟨a, aL, aM, aN⟩
      · exact absurd aN (disjoint_left.1 hd (mem_sdiff.2 ⟨aM, aL⟩))
    have pd : (C2 : Set Line).PairwiseDisjoint (· \ L) := by
      intro N hN N' hN' ne
      rw [Function.onFun, disjoint_left]
      intro y yN yN'
      obtain ⟨a, aL, aM, aN⟩ := meetL N hN
      obtain ⟨b, bL, bM, bN'⟩ := meetL N' hN'
      have ab : a = b := by
        by_contra hab
        have := g.linear M fM L hL neM
        have h2 : ({a, b} : Finset P) ⊆ M ∩ L := by
          intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact mem_inter.2 ⟨aM, aL⟩
          · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨bM, bL⟩
        have := card_le_card h2
        rw [card_pair hab] at this
        omega
      subst ab
      have fN := (inT N (mem_filter.1 (mem_filter.1 hN).1).1).1
      have fN' := (inT N' (mem_filter.1 (mem_filter.1 hN').1).1).1
      exact ne (g.eq fN fN' (show a ≠ y from fun e => (mem_sdiff.1 yN).2 (e ▸ aL)) aN
        (mem_sdiff.1 yN).1 bN' (mem_sdiff.1 yN').1)
    have hsum : 2 * C2.card ≤ (C2.biUnion (· \ L)).card := by
      rw [card_biUnion pd]
      have := card_nsmul_le_sum C2 (fun N => (N \ L).card) 2
        (fun N hN => (inT N (mem_filter.1 (mem_filter.1 hN).1).1).2.2)
      simpa [mul_comm] using this
    refine hsum.trans (card_le_card ?_)
    intro y hy
    obtain ⟨N, hN, yN⟩ := mem_biUnion.1 hy
    obtain ⟨a, aL, aM, aN⟩ := meetL N hN
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 yN).2⟩, fun yM => ?_⟩
    exact (mem_filter.1 (mem_filter.1 hN).1).2.1 (g.eq fM
      (inT N (mem_filter.1 (mem_filter.1 hN).1).1).1
      (show a ≠ y from fun e => (mem_sdiff.1 yN).2 (e ▸ aL)) aM yM aN (mem_sdiff.1 yN).1)
  have split : C2.card + C1.card = C.card :=
    card_filter_add_card_filter_not (fun N => Disjoint (M \ L) N)
  have h9 := le_trans h1 (six_mul _ _ (by omega))
  omega

end LL

