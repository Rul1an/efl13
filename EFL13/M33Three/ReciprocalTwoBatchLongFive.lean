module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeLong
public import EFL13.M33Three.ReciprocalTwoBatchGapTriples
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option autoImplicit false
variable {T : Family} {R : Rows4}

theorem twoOnly (tri : ∀ M ∈ T, M.card = 3) (lin : EFL13Geometry.Linear T)
    {Y : LL.Line} (n : Y.card = 5) : (T.filter fun e => e ⊆ Y).card ≤ 2 := by
  by_contra! h
  obtain ⟨L,l,M,m,ne⟩ := Finset.one_lt_card.mp (show 1 < (T.filter fun e => e ⊆ Y).card by omega)
  obtain ⟨hl,sl⟩ := mem_filter.mp l
  obtain ⟨hm,sm⟩ := mem_filter.mp m
  have sub := union_subset sl sm
  have sum := card_union_add_card_inter L M
  rw [tri L hl,tri M hm] at sum
  have bound := lin L hl M hm ne
  have eq := eq_of_subset_of_card_le sub (by omega)
  have both : (T.filter fun e => e ⊆ Y) ⊆ {L,M} := by
    intro N mem
    obtain ⟨hn,sn⟩ := mem_filter.mp mem
    by_contra bad
    simp only [mem_insert,mem_singleton,not_or] at bad
    have left := lin N hn L hl bad.1
    have right := lin N hn M hm bad.2
    have inc : N ⊆ (N ∩ L) ∪ (N ∩ M) := by
      intro x hx
      have inside := sn hx
      rw [← eq] at inside
      rcases mem_union.mp inside with u|u
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hx,u⟩))
      exact mem_union.mpr (.inr (mem_inter.mpr ⟨hx,u⟩))
    have cap := (card_le_card inc).trans (card_union_le _ _)
    rw [tri N hn] at cap
    omega
  have size := card_le_card both
  rw [card_pair ne] at size
  exact h.not_ge size

theorem shortFive {A : Family} (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 5)
    (lin : EFL13Geometry.Linear T) (a : Row firstNine A) (small : A.card ≤ 2) : MayAdd T A := by
  have ys : 5 ≤ (firstNine \ support A).card := by
    have bound := le_card_sdiff (support A) firstNine
    rw [a.card, show firstNine.card = 9 by decide +kernel] at bound
    omega
  obtain ⟨Y,sub,n⟩ := exists_subset_card_eq ys
  let blocked := T.biUnion fun M => (M ∩ Y).powersetCard 2
  have cap : blocked.card ≤ T.card + 2 * (T.filter fun L => L ⊆ Y).card := internalCap tri
  have limit : blocked.card ≤ T.card + 2 * 2 := cap.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 (twoOnly tri lin n)))
  have low : (Y.powersetCard 2).card = 10 := by rw [card_powersetCard,n]; decide
  obtain ⟨e,he,free⟩ := exists_mem_notMem_of_card_lt_card
    (show blocked.card < (Y.powersetCard 2).card by omega)
  obtain ⟨inside,two⟩ := mem_powersetCard.mp he
  have incl : e ⊆ firstNine := (inside.trans sub).trans sdiff_subset
  have onNet : e ∈ net firstNine T := by
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl,two⟩,?_⟩))
    exact fun M m sub' => free (mem_biUnion.mpr ⟨M,m,mem_powersetCard.mpr
      ⟨subset_inter sub' inside,two⟩⟩)
  exact ⟨e,onNet,incl,two,fun d m => disjoint_left.mpr fun _ hx hd =>
    (mem_sdiff.mp (sub (inside hx))).2 (mem_biUnion.mpr ⟨d,m,hd⟩)⟩

theorem reachFive {A : Family} (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 5) (lin : EFL13Geometry.Linear T)
    (a : Row firstNine A) (s : A ⊆ net firstNine T) {k : ℕ} (limit : k ≤ 4) (low : A.card ≤ k) :
    ∃ B, A ⊆ B ∧ Row firstNine B ∧ B ⊆ net firstNine T ∧ Done T B k := by
  by_cases eq : A.card = k
  · exact ⟨A,Subset.rfl,a,s,Or.inl eq⟩
  by_cases more : MayAdd T A
  · obtain ⟨e,m,inside,two,fresh⟩ := more
    have ne : e ∉ A := by
      intro h
      have := disjoint_self.mp (fresh e h)
      simp [this] at two
    have row' : Row firstNine (insert e A) := by
      refine ⟨?_,?_,?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl|h
        · exact inside
        exact a.inside _ h
      · intro d hd
        rcases mem_insert.mp hd with rfl|h
        · exact two
        exact a.size _ h
      intro d hd g hg ng
      rcases mem_insert.mp hd with rfl|h <;> rcases mem_insert.mp hg with rfl|n
      · exact (ng rfl).elim
      · exact fresh _ n
      · exact (fresh _ h).symm
      exact a.apart _ h _ n ng
    have size : (insert e A).card = A.card + 1 := card_insert_of_notMem ne
    obtain ⟨B,h,b,t,done'⟩ := reachFive tri few lin row' (insert_subset m s) limit (by omega)
    exact ⟨B,(subset_insert _ _).trans h,b,t,done'⟩
  have : 3 ≤ A.card := by
    by_contra! h
    exact more (shortFive tri few lin a (by omega))
  exact ⟨A,Subset.rfl,a,s,Or.inr ⟨by omega,more⟩⟩
termination_by k - A.card
decreasing_by omega

theorem solveFive (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 5) (lin : EFL13Geometry.Linear T)
    (valid : ValidRows T R) (ord : Antitone (fun i => (R i).card)) (lo : 8 ≤ mass R)
    (short : (R 2).card ≤ 3) (tab : Table T) : Nonempty (OddTwo.Plan firstNine T R) := by
  have low (i : Fin 4) : (R i).card ≤ target i := by
    unfold target
    split
    · have sub : support (R i) ⊆ firstNine := by
        intro x m
        obtain ⟨e,h,k⟩ := mem_biUnion.mp m
        exact (valid.rows i).inside e h k
      have := card_le_card sub
      rw [(valid.rows i).card,firstNine,card_map,card_univ,Fintype.card_fin] at this
      omega
    next h => exact (ord (le_of_not_gt h)).trans short
  choose B sub rows onNet done' using fun i => reachFive tri few lin (valid.rows i) (valid.sub i)
    (show target i ≤ 4 by unfold target; split <;> omega) (low i)
  obtain ⟨σ,f,v,p,sy,st,works,cert,fits⟩ := tab B rows onNet done'
  have moved : mass (fun i => send σ (R i)) = mass R := by simp only [mass,send_size]
  have ret : Nonempty (OddTwo.Plan (firstNine.map σ) (send σ T) (fun i => send σ (R i))) := by
    rw [sy,st]
    exact longPlan (moveValid valid sy st) (by rw [moved]; exact lo) works
      (fun i => pushFits ((fits i).restrictRows (sub i))) cert.robust
  obtain ⟨D⟩ := ret
  exact D.pull


end EFL13M33Three.QuadNine.OddThree.LongRows
