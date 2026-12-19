module
public import EFL13.M33Three.LeafPaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

variable {T : Finset C}

theorem advance (three : L.card = 3) (s : Ready L H R c T) (hi : i ∈ T)
    (best : ∀ j ∈ T, rows L H R c j = L → rows L H R c i = L) :
    ∃ (H' R' : Family) (b : Line → C), H' ∪ R' = H ∪ R ∧ Ready L H' R' b (T.erase i) := by
  let W := rows L H R c i
  have sub : W ⊆ L := filter_subset _ _
  have high (x) (hx : x ∈ W) := (mem_filter.mp hx).2.1
  obtain ⟨f,inj,ok⟩ := column three s.pair s.cross (s.offers i hi) sub high (s.wide i hi)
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
    fun x hx => (le x).trans (s.rest x hx),?_,?_,?_⟩
  · rw [union_assoc,union_sdiff_of_subset inc]
  · apply disjoint_left.mpr
    intro e h r
    obtain ⟨a,n⟩ := mem_sdiff.mp r
    exact disjoint_left.mp s.dis ((mem_union.mp h).resolve_right n) a
  · intro j hj
    obtain ⟨ji,t⟩ := mem_erase.mp hj
    unfold Many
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
  intro j hj hjall
  obtain ⟨ji,t⟩ := mem_erase.mp hj
  have after (x) (hx : x ∈ L) : 8 ≤ d (R \ M) x ∧ j ∉ used (H ∪ M) b x :=
    (mem_filter.mp (show x ∈ rows L (H ∪ M) (R \ M) b j by rw [hjall]; exact hx)).2
  have before : rows L H R c j = L := by
    apply Subset.antisymm (filter_subset _ _)
    intro x hx
    obtain ⟨a,n⟩ := after x hx
    exact mem_filter.mpr ⟨hx,a.trans (le x),fun h => n ((same x j ji).mpr h)⟩
  have eq : W = L := best j t before
  have hi' : ∀ x ∈ L, 8 ≤ d (R \ band L f) x := by
    intro x hx
    have h := (after x hx).1
    unfold M at h
    rw [eq] at h
    exact h
  change Wide L (R \ band W f)
  rw [eq]
  rw [eq] at inj out
  exact nextWide three s.pair s.cross inj out hi'

theorem finish (three : L.card = 3) (s : Ready L H R c T) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b := by
  induction T using Finset.strongInductionOn generalizing H R c with
  | _ T ih =>
    by_cases pos : T.Nonempty
    · obtain ⟨i,hi,best⟩ := priority L H R c pos
      obtain ⟨F,S,u,eq,r⟩ := advance three s hi best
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
