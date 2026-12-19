module
public import EFL13.M33Three.ReciprocalReserveJoin
@[expose] public section

namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset

theorem joinThreeLast {Q A B : Family} {a b : Fin 13}
    (lin : Linear Q) (ab : a ≠ b) (aq : A ⊆ Q) (bq : B ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ L.card ≤ 3)
    (hb : ∀ L ∈ B, b ∈ L ∧ a ∉ L ∧ L.card ≤ 3)
    (sa : A.card ≤ 3) (sb : B.card ≤ 1) :
    ∃ f : Line → Fin 13, Proper (A ∪ B) f ∧ ∀ L ∈ A ∪ B, 10 ≤ (f L).val := by
  classical
  -- Only the lines at a need linearity. The b row has at most one line.
  have _ := ab
  have _ := bq
  let H : Line := univ.filter (fun i => 10 ≤ i.val)
  have size : H.card = 3 := by decide +kernel
  obtain ⟨index⟩ : Nonempty (↥A ↪ ↥H) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_coe,size];exact sa)
  let u (L : Line) := if m : L ∈ A then (index ⟨L,m⟩).val else (10 : Fin 13)
  have inj : Set.InjOn u (↑A : Set Line) := by
    intro L l M m e
    simp only [u,dite_eq_left (show L ∈ A from l),dite_eq_left (show M ∈ A from m)] at e
    exact congrArg Subtype.val (index.injective (Subtype.ext e))
  have choose (M) (m : M ∈ B) : ∃ i ∈ H, ¬ Blocks A u M i := by
    let F := A.filter (fun L => (L ∩ M).Nonempty)
    let cut (L : Line) := L.erase a ∩ M.erase b
    have pos (L) (l : L ∈ F) : 1 ≤ (cut L).card := by
      obtain ⟨la,p,h⟩ := mem_filter.mp l
      obtain ⟨pl,pm⟩ := mem_inter.mp h
      exact card_pos.mpr ⟨p,mem_inter.mpr
        ⟨mem_erase.mpr ⟨fun e => (hb M m).2.1 (e ▸ pm),pl⟩,
         mem_erase.mpr ⟨fun e => (ha L la).2.1 (e ▸ pl),pm⟩⟩⟩
    have dis (L) (l : L ∈ F) (N) (n : N ∈ F) (ne : L ≠ N) :
        Disjoint (cut L) (cut N) := by
      have la := (mem_filter.mp l).1
      have na := (mem_filter.mp n).1
      exact (punctured_disjoint lin a (aq la) (aq na) (ha _ la).1 (ha _ na).1 ne).mono
        inter_subset_left inter_subset_left
    have sub : F.biUnion cut ⊆ M.erase b := by
      intro p h
      obtain ⟨_,_,hp⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hp).2
    have sum := card_le_card sub
    rw [card_biUnion dis,card_erase_of_mem (hb M m).1] at sum
    have bound : F.card ≤ M.card - 1 := by
      simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum pos).trans sum
    have few : (F.image u).card < H.card :=
      lt_of_le_of_lt (card_image_le.trans bound) (by have := (hb M m).2.2;omega)
    obtain ⟨i,hi,free⟩ := exists_mem_notMem_of_card_lt_card few
    refine ⟨i,hi,?_⟩
    rintro ⟨L,l,h,e⟩
    exact free (mem_image.mpr ⟨L,mem_filter.mpr ⟨l,h⟩,e⟩)
  have common : ∃ i ∈ H, ∀ M ∈ B, ¬ Blocks A u M i := by
    by_cases nonempty : B.Nonempty
    · obtain ⟨M,m⟩ := nonempty
      obtain ⟨i,hi,x⟩ := choose M m
      exact ⟨i,hi,fun N n => (card_le_one.mp sb M m N n) ▸ x⟩
    exact ⟨10,by decide +kernel,fun M m => False.elim (nonempty ⟨M,m⟩)⟩
  obtain ⟨i,hi,free⟩ := common
  have proper : Proper B (fun _ => i) :=
    fun L l N n ne _ => False.elim (ne (card_le_one.mp sb L l N n))
  refine ⟨_,layOK (injOK inj) proper free,?_⟩
  intro L _
  unfold lay
  split
  · next l =>
    rw [show u L = (index ⟨L,l⟩).val from dite_eq_left l]
    exact (mem_filter.mp (index ⟨L,l⟩).property).2
  exact (mem_filter.mp hi).2

end EFL13M33Three.NineSplit
