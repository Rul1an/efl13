module
public import EFL13.M33Three.NineDecode
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

variable {Q : Family} {T L : Line} {a b c : Fin 13} {σ : Equiv.Perm (Fin 13)}
    {s : List Nat} {d : Deck}

theorem fixed_info (lin : Linear Q) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (h : L ∈ fixed9 Q T a) : L ∈ Q ∧ ∀ x ∈ T, x ≠ a → x ∉ L := by
  rcases mem_union.mp h with out|star
  · obtain ⟨hl,zero⟩ := mem_filter.mp out
    refine ⟨(mem_filter.mp hl).1,?_⟩
    intro x xt _ xl
    have := card_pos.mpr (show (T ∩ L).Nonempty from ⟨x,mem_inter.mpr ⟨xt,xl⟩⟩)
    omega
  obtain ⟨ne,l⟩ := mem_erase.mp star
  obtain ⟨u,al⟩ := mem_filter.mp l
  have ha : a ∈ T := by simp [eq]
  have dis := punctured_disjoint lin a (mem_filter.mp ht).1 (mem_filter.mp u).1 ha al ne.symm
  exact ⟨(mem_filter.mp u).1,fun x xt xa xl =>
    disjoint_left.mp dis (mem_erase.mpr ⟨xa,xt⟩) (mem_erase.mpr ⟨xa,xl⟩)⟩

theorem remainder_pair (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (hl : L ∈ core Q T) (no : L ∉ fixed9 Q T a) :
    (cutPair b c L).card = 2 ∧ Disjoint (cutPair b c L) T := by
  obtain ⟨m,how⟩ := mem_filter.mp hl
  obtain ⟨ne,lq⟩ := mem_erase.mp m
  have an : a ∉ L := by
    intro al
    have three := how.resolve_right (fun dis => disjoint_left.mp dis al (by simp [eq]))
    exact no (mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr ⟨lq,three⟩,al⟩⟩))
  have same : cutPair b c L = L \ T := by
    ext x
    simp [cutPair,eq]
    grind
  rw [same]
  refine ⟨?_,sdiff_disjoint⟩
  have sum := card_sdiff_add_card_inter L T
  have le := lin L lq T (mem_filter.mp ht).1 ne
  by_cases three : L.card = 3
  · have nz : (L ∩ T).card ≠ 0 := by
      intro zero
      rw [inter_comm] at zero
      exact no (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨lq,three⟩,zero⟩))
    omega
  have dis := how.resolve_left three
  have zero : (L ∩ T).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
  have := sz L lq
  have := cap L lq
  omega

private theorem smallPairs : MaskCompletion.pairs.all (fun m => decide (m < 8192)) = true := by
  decide +kernel

theorem tail_covered (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (fill : fillOK s d = true) (hl : L ∈ core Q T) (no : L ∉ fixed9 Q T a) :
    Tail d ((cutPair b c L).map σ.toEmbedding) := by
  let U := cutPair b c L
  let X := U.map σ.toEmbedding
  obtain ⟨size,dis⟩ := remainder_pair lin sz cap eq ht hl no
  have uncovered : ∀ K ∈ decoded s, ¬ X ⊆ K := by
    rw [← move]
    intro K hk sub
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hk
    have inc : U ⊆ M := by
      intro x hx
      exact (mem_map' σ.toEmbedding).mp (sub ((mem_map' σ.toEmbedding).mpr hx))
    have low := card_le_card (show U ⊆ L ∩ M from subset_inter sdiff_subset inc)
    have high := lin L (mem_erase.mp (mem_filter.mp hl).1).2 M
      (fixed_info lin eq ht hm).1 (fun e => no (e.symm ▸ hm))
    change U.card = 2 at size
    omega
  have done : X ∈ decoded (MaskCompletion.filled s) := by
    rw [MaskCompletion.physical]
    exact mem_union_right _ (mem_missing.mpr ⟨by rw [show X = U.map σ.toEmbedding from rfl,card_map]; exact size,uncovered⟩)
  simp only [decoded,mem_image,List.mem_toFinset] at done
  obtain ⟨m,hm,ex⟩ := done
  have fresh : m ∉ s := fun ms => uncovered X (by rw [← ex]; exact mem_image_of_mem _ (List.mem_toFinset.mpr ms)) (Subset.refl _)
  have bd := of_decide_eq_true (List.all_eq_true.mp smallPairs _
    (List.mem_filter.mp ((List.mem_append.mp hm).resolve_left fresh)).1)
  have missing (x : Fin 13) (xt : x ∈ T) : m.testBit (σ x).val ≠ true := by
    intro bit
    have h : σ x ∈ line m := mem_line.mpr bit
    rw [ex] at h
    exact disjoint_left.mp dis ((mem_map' σ.toEmbedding).mp h) xt
  have h1 := missing a (by simp [eq])
  have h2 := missing b (by simp [eq])
  have h3 := missing c (by simp [eq])
  rw [fix.1] at h1
  rw [fix.2.1] at h2
  rw [fix.2.2] at h3
  have h := List.all_eq_true.mp fill _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  obtain ⟨r,hr,er⟩ := List.mem_map.mp (h.resolve_left
    (fun z => z.elim (fun y => y.elim (fun w => w.elim fresh h1) h2) h3))
  exact ⟨r,hr,by rw [er];exact ex,by rw [er];exact bd⟩
end EFL13M33Three.NineSplit
