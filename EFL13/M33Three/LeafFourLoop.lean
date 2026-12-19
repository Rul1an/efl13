module
public import EFL13.M33Three.LeafFourReach
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

variable {T : Finset C}

theorem advanceFour (four : L.card = 4) (s : FourReady L H R c T) (hi : i ∈ T)
    (best : ∀ j ∈ T, 3 ≤ (rows L H R c j).card → 3 ≤ (rows L H R c i).card) :
    ∃ (H' R' : Family) (b : Line → C), H' ∪ R' = H ∪ R ∧ FourReady L H' R' b (T.erase i) := by
  let W := rows L H R c i
  have sub : W ⊆ L := filter_subset _ _
  have high (x) (hx : x ∈ W) := (mem_filter.mp hx).2.1
  obtain ⟨f,inj,ok⟩ := fourColumn four s.pair s.cross (s.offers i hi) sub high (s.few W sub high) (s.wide i hi)
  have out (x) (hx : x ∈ W) := (ok _ hx).1
  have edge (x) (hx : x ∈ W) := (ok _ hx).2.1
  let M := band W f
  have inc : M ⊆ R := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact edge _ hx
  have dis := Disjoint.mono_right inc s.dis
  obtain ⟨b,hb,same⟩ := paintBand s.valid sub inj out
    (fun x hx => ⟨(mem_filter.mp hx).2.2,(ok x hx).2.2⟩) dis
  have pair : Pairs (R \ M) := fun _ h => s.pair _ (mem_sdiff.mp h).1
  have le (x) : d (R \ M) x ≤ d R x := card_le_card (filter_subset_filter _ sdiff_subset)
  refine ⟨H ∪ M,R \ M,b,?_,hb,pair,?_,smaller s.cross sdiff_subset,
    fun x hx => (le x).trans (s.rest x hx),?_,?_,?_,?_,?_⟩
  · rw [union_assoc,union_sdiff_of_subset inc]
  · apply disjoint_left.mpr
    intro e h r
    obtain ⟨a,n⟩ := mem_sdiff.mp r
    exact disjoint_left.mp s.dis ((mem_union.mp h).resolve_right n) a
  · intro j hj
    obtain ⟨ji,t⟩ := mem_erase.mp hj
    unfold Supply
    unfold M
    simp only [same _ j ji]
    exact s.offers _ t
  · intro x hx
    have eq : T.erase i \ used (H ∪ M) b x = (T \ used H c x).erase i := by
      ext k
      simp only [mem_sdiff,mem_erase]
      by_cases ne : k = i
      · simp [ne]
      rw [same _ k ne]
      tauto
    rw [eq,card_erase_eq_ite]
    have room := s.funds x hx
    have drop : d (R \ M) x + (if x ∈ W then 1 else 0) = d R x := rowDrop out edge x hx
    by_cases enough : d R x ≤ 7
    · have := le x; omega
    split
    · rename_i h
      have m : x ∈ W := mem_filter.mpr ⟨hx,by omega,(mem_sdiff.mp h).2⟩
      rw [ite_eq_left m] at drop
      omega
    have := le x
    omega
  · intro A subA h
    exact s.few A subA (fun x hx => (h x hx).trans (le x))
  · intro A subA h size
    obtain ⟨x,hx,t⟩ := s.strict A subA (fun x hx => (h x hx).trans (le x)) size
    exact ⟨x,hx,(le x).trans t⟩
  intro j hj big
  obtain ⟨ji,t⟩ := mem_erase.mp hj
  let V := rows L (H ∪ M) (R \ M) b j
  have vsub : V ⊆ L := filter_subset _ _
  have bound (x) (hx : x ∈ V) := (mem_filter.mp hx).2.1
  have before : V ⊆ rows L H R c j := by
    intro x hx
    obtain ⟨a,n⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨vsub hx,a.trans (le x),fun h => n ((same x j ji).mpr h)⟩
  have large : 3 ≤ W.card := best j t (big.trans (card_le_card before))
  obtain ⟨p,hp,frozen⟩ := s.strict W sub high large
  have few := s.few (W ∪ V) (union_subset sub vsub) (by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact high x a
    exact (bound x a).trans (le x))
  have eq : V = W ∪ V := eq_of_subset_of_card_le subset_union_right (few.trans big)
  have pv : p ∈ V := by rw [eq]; exact mem_union_left _ hp
  have drop : d (R \ M) p + (if p ∈ W then 1 else 0) = d R p := rowDrop out edge p (sub hp)
  rw [ite_eq_left hp] at drop
  have k : 8 ≤ d (R \ M) p := bound p pv
  omega

theorem finishFour (four : L.card = 4) (s : FourReady L H R c T) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b := by
  induction T using Finset.strongInductionOn generalizing H R c with
  | _ T ih =>
    by_cases pos : T.Nonempty
    · obtain ⟨i,hi,best⟩ := priorityFour L H R c pos
      obtain ⟨F,S,u,eq,r⟩ := advanceFour four s hi best
      rw [← eq]
      exact ih _ (erase_ssubset hi) r
    have zero := not_nonempty_iff_eq_empty.mp pos
    subst T
    have bound (p) : d R p ≤ 7 := by
      by_cases h : p ∈ L
      · simpa using s.funds p h
      exact (s.rest p h).trans (by decide)
    have mem (p) (dp : d R p = 7) : p ∈ L := by
      by_contra n
      have := s.rest p n
      omega
    have thin : Thin R := by
      intro p q r hp hq _ e _
      exact (mem_compl.mp (s.cross p (mem p hp) (near.mpr e)) (mem q hq)).elim
    obtain ⟨b,hb,_⟩ := last s.pair bound thin c s.valid
    exact ⟨b,hb⟩

end EFL13M33Three.Outside.Regular.Leaf
