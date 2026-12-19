module
public import EFL13.QuadHall.Seed
@[expose] public section
namespace EFLQuadHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star

/-- Two disjoint internal pairs carrying one colour can be folded back into their common quad. -/
theorem fold {S R : Family} {U : EFL13Geometry.Line} {d : EFL13Geometry.Line → Nat}
    (valid : Valid (S ∪ R) d) (separate : Disjoint S R) (cover : U ⊆ R.biUnion id)
    (fixed : ∀ L ∈ R, d L = 12) : EFL13Completion.Colorable (insert U S) := by
  classical
  have avoid (M) (m : M ∈ S) (hit : (M ∩ U).Nonempty) : d M ≠ 12 := by
    obtain ⟨z,zm⟩ := hit
    obtain ⟨N,n,zn⟩ := mem_biUnion.mp (cover (mem_inter.mp zm).2)
    have ne : M ≠ N := fun h => disjoint_left.mp separate m (h ▸ n)
    exact (fixed N n) ▸ valid.2 M (mem_union_left _ m) N (mem_union_right _ n) ne
      ⟨z,mem_inter.mpr ⟨(mem_inter.mp zm).1,zn⟩⟩
  let c (M : ↥(insert U S)) : Fin 13 :=
    if eq : M.val = U then 12 else ⟨d M.val,valid.1 _ (mem_union_left _ ((mem_insert.mp M.property).resolve_left eq))⟩
  refine ⟨c,?_⟩
  intro L M ne meet eq
  have diff : L.val ≠ M.val := fun e => ne (Subtype.ext e)
  obtain ⟨x,xl,xm⟩ := meet
  have same := congrArg Fin.val eq
  by_cases lu : L.val = U <;> by_cases mu : M.val = U
  · exact diff (lu.trans mu.symm)
  · have m := (mem_insert.mp M.property).resolve_left mu
    apply avoid M.val m ⟨x,mem_inter.mpr ⟨xm,lu ▸ xl⟩⟩
    simpa [c,lu,mu] using same.symm
  · have l := (mem_insert.mp L.property).resolve_left lu
    apply avoid L.val l ⟨x,mem_inter.mpr ⟨xl,mu ▸ xm⟩⟩
    simpa [c,lu,mu] using same
  · have l := (mem_insert.mp L.property).resolve_left lu
    have m := (mem_insert.mp M.property).resolve_left mu
    apply valid.2 _ (mem_union_left _ l) _ (mem_union_left _ m) diff ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩
    simpa [c,lu,mu] using same

/-- The selected stars only need to colour genuine pairs. Other virtual pairs serve for degree arithmetic. -/
theorem fold_plan {Q D R : Family} {U : EFL13Geometry.Line} (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (one : Q.filter (·.card = 4) = {U})
    (few : (Q.filter (·.card = 3)).card ≤ 21) (de : EFLMixedPairs.pairs Q = D)
    (sub : R ⊆ U.powersetCard 2) (matchR : matching R = true) (cover : U ⊆ R.biUnion id)
    (separate : Disjoint D R) (a : Edge) (placed : wellPlaced (D ∪ U.powersetCard 2) a 0 = true)
    (xs : List (Fin 13)) (ok : targetRows (D ∪ U.powersetCard 2) D (gainAt [a]) R xs = true) :
    EFL13Completion.Colorable Q := by
  have hu : U ∈ Q := (mem_filter.mp (one ▸ mem_singleton_self U : U ∈ Q.filter (·.card = 4))).1
  let X := expand Q U
  have geo := expanded_space g hu
  obtain ⟨rk,p,t⟩ := expanded_data cap one
  rw [de] at p
  have part (L) (l : L ∈ Q) : L ∈ insert U (T X ∪ D) := by
    have lo := g.size L l
    have hi := cap L l
    by_cases two : L.card = 2
    · exact mem_insert_of_mem (mem_union_right _ (de ▸ (mem_filter.mpr ⟨l,two⟩ : L ∈ EFLMixedPairs.pairs Q)))
    by_cases three : L.card = 3
    · exact mem_insert_of_mem (mem_union_left _ (t ▸ mem_filter.mpr ⟨l,three⟩))
    exact mem_insert.mpr (.inl (mem_singleton.mp (one ▸ (mem_filter.mpr ⟨l,by omega⟩ : L ∈ Q.filter (·.card = 4)))))
  have pR : R ⊆ P X := p ▸ sub.trans subset_union_right
  obtain ⟨c,v,f,shared,fixed⟩ := seed geo rk (t ▸ few) a (p ▸ placed) pR matchR
  obtain ⟨d,vv,hold⟩ := rows_target geo rk (gainAt [a]) xs (D := D) (R := R)
    (p ▸ subset_union_left) pR Subset.rfl v f shared (p ▸ ok)
  apply EFL13Completion.restrict part
  apply fold (d := d) (by simpa only [union_assoc] using vv) _ cover (fun L l => (hold L l).trans (fixed L l))
  apply disjoint_left.mpr
  intro L l r
  rcases mem_union.mp l with tr | dr
  · have sz := (mem_powersetCard.mp (sub r)).2
    have sz' := (mem_filter.mp tr).2
    omega
  · exact disjoint_left.mp separate dr r
end EFLQuadHall
