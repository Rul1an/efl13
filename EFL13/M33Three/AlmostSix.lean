module
public import EFL13.M33Three.AlmostCore
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry Finset
variable {Q S : Family} {h x : Fin 13}
theorem small_vertex (lin : Linear Q) (a : Almost Q x h)
    (sub : S ⊆ tri Q) (non : S.Nonempty) :
    ∃ T ∈ S, (touch S T).card < 6 := by
  by_contra! big
  have ts : tri S = S := filter_eq_self.mpr fun T ht => (mem_filter.mp (sub ht)).2
  have ls : Linear S := fun T ht U hu => lin T (mem_filter.mp (sub ht)).1 U (mem_filter.mp (sub hu)).1
  have edge (T) (ht : T ∈ S) : 9 ≤ ∑ p ∈ T, degree S p := by
    have mem : T ∈ tri S := ts.symm ▸ ht
    have hh := hits_exact ls mem
    change _ + _ = (tri S).card + 2 at hh
    have incl : insert T (touch S T) ⊆ near S T := by
      intro A ha
      rcases mem_insert.mp ha with rfl|b
      · exact near_iff.mpr ⟨mem,card_pos.mp (by rw [inter_self,(mem_filter.mp mem).2]; decide)⟩
      obtain ⟨hA,hit⟩ := mem_filter.mp b
      exact near_iff.mpr ⟨ts.symm ▸ (mem_erase.mp hA).2,hit⟩
    have le := card_le_card incl
    rw [card_insert_of_notMem (by simp [touch]),near,
      card_sdiff_of_subset (show away S T ⊆ tri S from filter_subset _ _)] at le
    have := big T ht
    omega
  apply separated lin a sub non
  intro p hp ne
  have step (T) (ht : T ∈ S) (pt : p ∈ T) :
      3 ≤ degree S p + (if h ∈ T then 1 else 0) := by
    have bound (y) (_ : y ∈ T.erase p) : degree S y ≤ 3 + if h = y then 1 else 0 := by
      have le : degree S y ≤ degree Q y := by unfold degree; rw [ts]; exact card_le_card (filter_subset_filter _ sub)
      split
      · next eq => subst y; rw [a.high] at le; exact le
      · next no => exact le.trans (a.cap y (Ne.symm no))
    have top := sum_le_sum bound
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem pt,
      (mem_filter.mp (sub ht)).2,sum_ite_eq] at top
    simp only [mem_erase] at top
    have bot := edge T ht
    rw [← add_sum_erase _ _ pt] at bot
    split at top
    · next hy => rw [ite_eq_left hy.2]; omega
    · omega
  change 3 ≤ (S.filter (p ∈ ·)).card
  rw [← ts]
  change 3 ≤ degree S p
  by_contra! bad
  obtain ⟨T,st,pt⟩ := mem_biUnion.mp hp
  have low := step T st pt
  have hit (U) (su : U ∈ S) (pu : p ∈ U) : h ∈ U := by
    have := step U su pu
    split at this <;> first | assumption | omega
  have one : S.filter (p ∈ ·) ⊆ {T} := by
    intro U hu
    obtain ⟨su,pu⟩ := mem_filter.mp hu
    apply mem_singleton.mpr
    by_contra diff
    exact disjoint_left.mp (punctured_disjoint ls p su st pu pt diff)
      (mem_erase.mpr ⟨ne.symm,hit U su pu⟩) (mem_erase.mpr ⟨ne.symm,hit T st pt⟩)
  have le : degree S p ≤ 1 := by unfold degree; rw [ts]; exact (card_le_card one).trans (by simp)
  split at low <;> omega

theorem six_almost (lin : Linear Q) (a : Almost Q x h) : ∃ c, Paint (tri Q) c := by
  suffices grow : ∀ S ⊆ tri Q, ∃ c, Paint S c from grow _ Subset.rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub
    by_cases non : S.Nonempty
    · obtain ⟨T,st,can⟩ := small_vertex lin a sub non
      obtain ⟨c,ok⟩ := ih _ (erase_ssubset st) (erase_subset _ _ |>.trans sub)
      obtain ⟨z,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show ((touch S T).image c).card < (univ : Finset (Fin 6)).card from by
          rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt can)
      have free (A) (sa : A ∈ S) (at' : A ≠ T) (hit : (T ∩ A).Nonempty) : z ≠ c A :=
        fun e => fresh (mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_erase.mpr ⟨at',sa⟩,hit⟩,e.symm⟩)
      refine ⟨fun A => if A = T then z else c A,?_⟩
      intro A sa B sb ab hit
      by_cases a : A = T
      · subst A
        simpa [ab.symm] using free B sb ab.symm hit
      by_cases b : B = T
      · subst B
        rw [inter_comm] at hit
        simpa [ab] using (free A sa ab hit).symm
      simpa [a,b] using ok A (mem_erase.mpr ⟨a,sa⟩) B (mem_erase.mpr ⟨b,sb⟩) ab hit
    · exact ⟨fun _ => 0,fun A ha => (non ⟨A,ha⟩).elim⟩
end EFL13M33Three.Outside.Regular
