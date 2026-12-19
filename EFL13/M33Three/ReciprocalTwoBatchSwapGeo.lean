module
public import EFL13.M33Three.ReciprocalTwoBatchRetainedTwo
@[expose] public section
namespace EFL13M33Three.NineSplit.Swap444
open EFL13Geometry Finset Outside FourRepair
set_option maxHeartbeats 4400000
variable {Q : Family} {T U0 : Line} {a b c w : Fin 13}

/-- The outside endpoint can be chosen independently of the unretained triple. -/
theorem findW (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c) (dc : degree Q c = 4) :
    ∃ w ∈ Tᶜ, ({c,w} : Line) ∈ Q := by
  have := adj_size q.linear q.complete cap c
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (adj Q c).card by omega)
  exact ⟨y,mem_compl.mpr (excluded q.linear m h.mem (by simp [h.shape])),(adj_iff.mp m).2⟩

private theorem toPair {x : Fin 13} {M : Line} (q : LL.Space Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (m : M ∈ freshRow Q T x (fan60 Q T x)) :
    ∃ y ∈ adj Q x, ({x,y} : Line) = M := by
  have two := reservePair q cap m
  obtain ⟨mq,xm⟩ := mem_filter.mp (mem_erase.mp (mem_sdiff.mp m).1).2
  obtain ⟨y,hy⟩ := card_eq_one.mp
    (show (M.erase x).card = 1 by rw [card_erase_of_mem xm,two])
  have ne := (mem_erase.mp (show y ∈ M.erase x by rw [hy]; simp)).1
  have eq : ({x,y} : Line) = M := by rw [← hy,insert_erase xm]
  exact ⟨y,adj_iff.mpr ⟨ne.symm,eq.symm ▸ mq⟩,eq⟩

theorem geometry (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c) (da : degree Q a = 4) (db : degree Q b = 4)
    (dc : degree Q c = 4) (m : U0 ∈ fan60 Q T c) (wt : w ∈ Tᶜ)
    (pair : ({c,w} : Line) ∈ Q) :
    ∃ A B P : Line, A ⊆ Tᶜ ∧ B ⊆ Tᶜ ∧ U0 \ T ⊆ Tᶜ ∧ P ⊆ Tᶜ ∧
      A.card = 4 ∧ B.card = 4 ∧ (U0 \ T).card = 2 ∧ P.card = 3 ∧
      Disjoint (U0 \ T) P ∧ w ∉ U0 \ T ∧ w ∉ P ∧
      Q ⊆ insert {c,w} (retainedTwo Q T b c a (fan60 Q T b) (fan60 Q T c \ {U0})) ∪
        (A.image (fun x => ({a,x} : Line)) ∪ B.image (fun x => ({b,x} : Line)) ∪
         P.image (fun x => ({c,x} : Line)) ∪ {insert c (U0 \ T)}) := by
  have ct : c ∈ T := by simp [h.shape]
  have cw : c ≠ w := fun e => (mem_compl.mp wt) (e ▸ ct)
  have wq := adj_iff.mpr ⟨cw,pair⟩
  have out (x) (xt : x ∈ T) : adj Q x ⊆ Tᶜ :=
    fun _ n => mem_compl.mpr (excluded q.linear n h.mem xt)
  have four (x) (d : degree Q x = 4) : (adj Q x).card = 4 := by
    have := adj_size q.linear q.complete cap x
    omega
  have pu : (U0 \ T).card = 2 := fanPair60 q.linear h.mem ct m
  obtain ⟨mt,mc⟩ := mem_filter.mp (mem_erase.mp m).2
  have full : insert c (U0 \ T) = U0 := by
    apply eq_of_subset_of_card_le (insert_subset mc sdiff_subset)
    rw [card_insert_of_notMem (fun u => (mem_sdiff.mp u).2 ct),pu,(mem_filter.mp mt).2]
  let P := (adj Q c).erase w
  refine ⟨adj Q a,adj Q b,P,out a (by simp [h.shape]),out b (by simp [h.shape]),
    fun _ n => mem_compl.mpr (mem_sdiff.mp n).2,(erase_subset _ _).trans (out c ct),
    four a da,four b db,pu,?_,?_,?_,notMem_erase _ _,?_⟩
  · unfold P
    rw [card_erase_of_mem wq,four c dc]
  · exact disjoint_left.mpr fun _ z n =>
      excluded q.linear (mem_erase.mp n).2 mt mc (mem_sdiff.mp z).1
  · exact fun z => excluded q.linear wq mt mc (mem_sdiff.mp z).1
  intro L l
  by_cases k : L ∈ retainedTwo Q T b c a (fan60 Q T b) (fan60 Q T c \ {U0})
  · exact mem_union_left _ (mem_insert_of_mem k)
  have removed : L ∈ freshRow Q T b (fan60 Q T b) ∪ freshRow Q T c (fan60 Q T c \ {U0}) ∪
      freshRow Q T a (fan60 Q T a) :=
    Classical.byContradiction fun z => k (mem_sdiff.mpr ⟨l,z⟩)
  rcases mem_union.mp removed with r|r
  · rcases mem_union.mp r with b'|c'
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_image.mpr (toPair q cap b')))))
    by_cases u : L = U0
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr (u.trans full.symm)))
    have pure : L ∈ freshRow Q T c (fan60 Q T c) :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp c').1,fun t =>
        (mem_sdiff.mp c').2 (mem_sdiff.mpr ⟨t,fun z => u (mem_singleton.mp z)⟩)⟩
    obtain ⟨y,hy,eq⟩ := toPair q cap pure
    by_cases yw : y=w
    · subst y
      exact mem_union_left _ (mem_insert.mpr (.inl eq.symm))
    exact mem_union_right _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨y,mem_erase.mpr ⟨yw,hy⟩,eq⟩)))
  exact mem_union_right _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_image.mpr (toPair q cap r)))))

end EFL13M33Three.NineSplit.Swap444
