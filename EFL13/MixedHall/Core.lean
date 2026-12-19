module
public import EFL13.MixedHall.Terminal
@[expose] public section
namespace EFLMixedHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star EFLMixedPairs
def Extends (B : Family) (seed : EFL13Geometry.Line → Nat) (R : Family) :=
  ∃ c, Valid (B ∪ R) c ∧ ∀ L ∈ B, c L = seed L
structure Critical (Q : Family) (seed : EFL13Geometry.Line → Nat) (R : Family) : Prop where
  inside : R ⊆ P Q
  fails : ¬ Extends (bulk Q) seed R
  smaller : ∀ S, S ⊂ R → Extends (bulk Q) seed S

theorem minimal {Q : Family} (g : EFLLeeg15.Lineair Q) (seed : EFL13Geometry.Line → Nat)
    (bad : ¬ EFL13Completion.Colorable Q) : ∃ R, Critical Q seed R := by
  classical
  have full : ¬ Extends (bulk Q) seed (P Q) := by
    rintro ⟨c,valid,_⟩
    apply bad
    apply EFLM26OneQuad.to_completion
    apply EFLCritical.restrict (F := bulk Q ∪ P Q) _ ⟨c,valid⟩
    intro L l
    by_cases two : L.card=2
    · exact mem_union_right _ (mem_filter.mpr ⟨l,two⟩)
    · have h := g.size L l
      exact mem_union_left _ (mem_filter.mpr ⟨l,by omega⟩)
  let A := (P Q).powerset.filter (fun S => ¬ Extends (bulk Q) seed S)
  have m : P Q ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,full⟩
  obtain ⟨R,rr,small⟩ := A.exists_min_image card ⟨P Q,m⟩
  obtain ⟨sub,fail⟩ := mem_filter.mp rr
  have incl := mem_powerset.mp sub
  refine ⟨R,incl,fail,?_⟩
  intro S s
  by_contra h
  have sm : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (s.subset.trans incl),h⟩
  exact (not_lt_of_ge (small S sm)) (card_lt_card s)

theorem no_row {Q D R : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 5)
    {seed : EFL13Geometry.Line → Nat} (paired : PairFib (bulk Q) seed) (weight : Weight (bulk Q) seed)
    (crit : Critical Q seed R) (inc : D ⊆ P Q) (x : Fin 13) (N : EFL13Geometry.Line)
    (non : N.Nonempty) (out : x ∉ N) (sub : rowFamily x N ⊆ R) :
    ¬ ProofRow D (R \ rowFamily x N) x N (fun _ => 0) := by
  intro ok
  let A := rowFamily x N
  let G := R \ A
  have strictly : G ⊂ R := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro e
    obtain ⟨y,hy⟩ := non
    have m : spoke x y ∈ A := mem_image_of_mem _ hy
    exact (mem_sdiff.mp (e ▸ sub m : spoke x y ∈ G)).2 m
  obtain ⟨c,v,agree⟩ := crit.smaller G strictly
  have same {B : Finset Nat} : (bulk Q).filter (fun L => c L ∈ B) = (bulk Q).filter (fun L => seed L ∈ B) :=
    filter_congr (fun L l => by rw [agree L l])
  have wt : Weight (bulk Q) c := by intro B; rw [same]; exact weight B
  have pf : PairFib (bulk Q) c := by
    intro L l M m K k lm lk
    rw [agree L l,agree M m] at lm
    rw [agree L l,agree K k] at lk
    exact paired L l M m K k lm lk
  have gv : Valid G c := ⟨fun L l => v.1 L (mem_union_right _ l),
      fun L l M m => v.2 L (mem_union_right _ l) M (mem_union_right _ m)⟩
  have gp : PairGraph G := fun _ h => (mem_filter.mp (crit.inside (mem_sdiff.mp h).1)).2
  obtain ⟨c',inj,free⟩ := hall_for_subgraph g rk pf wt D inc gp gv x N (fun _ => 0)
    (fun _ _ => Nat.zero_le _) ok
  have fresh (y) (h : y ∈ N) : spoke x y ∉ bulk Q ∪ G := by
    have a : spoke x y ∈ A := mem_image_of_mem _ h
    intro clash
    rcases mem_union.mp clash with b | d
    · have two := (mem_filter.mp (crit.inside (sub a))).2
      have lo := (mem_filter.mp b).2
      omega
    · exact (mem_sdiff.mp d).2 a
  obtain ⟨z,valid,eq⟩ := extend_row v out fresh c' inj free
  have rhs : G ∪ A = R := sdiff_union_of_subset sub
  change Valid ((bulk Q ∪ G) ∪ A) z at valid
  apply crit.fails
  exact ⟨z,by simpa only [union_assoc,rhs] using valid,
    fun L l => (eq L (mem_union_left _ l)).trans (agree L l)⟩

end EFLMixedHall
