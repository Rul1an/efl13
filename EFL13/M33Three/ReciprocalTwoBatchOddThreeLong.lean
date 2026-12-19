module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeTransport
public import EFL13.M33Three.QuadNineQuartet
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3200000

/-- At mass at least eight, these six demands dominate all actual demands. -/
def LongPeak (d q z : ℕ) : Prop :=
  (d,q,z) ∈ ([(0,0,2),(0,1,1),(1,2,0),(2,0,1),(2,1,0),(4,0,0)] : List (ℕ × ℕ × ℕ))

private theorem bounds (R : Rows4) (lo : 8 ≤ mass R) (hi : ∀ i, (R i).card ≤ 4) :
    (group R 2).card + (group R 1).card + (group R 0).card ≤ 4 ∧
    2*(group R 2).card + 3*(group R 1).card + 4*(group R 0).card ≤ 8 := by
  let k (i : Fin 4) (n : ℕ) := if (R i).card = n then 1 else 0
  have card (n : ℕ) : (group R n).card = ∑ i, k i n := by
    simp [group,k]
  have first : (∑ i, (k i 2 + k i 1 + k i 0)) ≤ ∑ _i : Fin 4, 1 := by
    apply sum_le_sum
    intro i _
    unfold k
    split_ifs <;> omega
  have second : (∑ i, (2*k i 2 + 3*k i 1 + 4*k i 0 + (R i).card)) ≤ ∑ _i : Fin 4, 4 := by
    apply sum_le_sum
    intro i _
    have := hi i
    unfold k
    split_ifs <;> omega
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at first second
  simp only [card]
  unfold mass at lo
  omega

private theorem peak_exists (a b c : ℕ) (l : 2*a+3*b+4*c ≤ 8) :
    ∃ d q z, LongPeak d q z ∧ a ≤ d ∧ b ≤ q ∧ c ≤ z ∧ d ≤ 4 ∧ q ≤ 2 ∧ z ≤ 4 := by
  by_cases hc : c = 2
  · exact ⟨0,0,2,by unfold LongPeak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hc' : c = 1
  · by_cases hb : b = 0
    · exact ⟨2,0,1,by unfold LongPeak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨0,1,1,by unfold LongPeak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hb : b = 0
  · exact ⟨4,0,0,by unfold LongPeak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hb' : b = 1
  · exact ⟨2,1,0,by unfold LongPeak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨1,2,0,by unfold LongPeak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩

structure LongRobust (T : Family) (g : Line → Shade) (u : Shade) (pool : Board) : Prop where
  free : ∀ z ∈ pool, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
    ∀ e ∈ net firstNine T, z.1 ∈ e → g e ≠ z.2
  size : 4 ≤ pool.card
  many : 2 ≤ (singles T g u).card
  doubles : ∀ A, Row firstNine A → A ⊆ net firstNine T → Fits g u A →
    A.card = 2 → 4 ≤ (options pool g A).card
  tail : ∀ d q z, LongPeak d q z →
    ∀ U ⊆ pool, U.card = d → ∀ S ⊆ singles T g u, S.card = q →
    ∀ Z : Finset (Fin 4), Z.card = z → ∃ V : Request → Board,
      (∀ a, active S Z a → Good (pool \ U) g (row a) (V a)) ∧
      ∀ a b, active S Z a → active S Z b → ∀ x ∈ V a, x ∈ V b → a = b

private theorem reserve (I : Finset (Fin 4)) (O : Fin 4 → Board)
    (room : ∀ i ∈ I, I.card ≤ (O i).card) :
    ∃ f : Fin 4 → Cell, Set.InjOn f (↑I : Set (Fin 4)) ∧ ∀ i ∈ I, f i ∈ O i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => (0,0),by simp,by simp⟩
  | @insert x I fresh ih =>
    rw [card_insert_of_notMem fresh] at room
    obtain ⟨f,inj,mem⟩ := ih (fun i h =>
      Nat.le_trans (Nat.le_succ _) (room i (mem_insert_of_mem h)))
    have sz := room x (mem_insert_self _ _)
    obtain ⟨z,m,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (I.image f).card < (O x).card from lt_of_le_of_lt card_image_le sz)
    let g (i : Fin 4) := if i=x then z else f i
    have old {i} (h : i ∈ I) : g i = f i :=
      ite_eq_right (fun e : i = x => fresh (e ▸ h))
    have step : g x = z := ite_eq_left (rfl : x = x)
    refine ⟨g,?_,?_⟩
    · intro i hi j hj eq
      rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|v
      · rfl
      · exact (free (mem_image.mpr ⟨j,v,by rwa [step,old v,eq_comm] at eq⟩)).elim
      · exact (free (mem_image.mpr ⟨i,u,by rwa [step,old u] at eq⟩)).elim
      exact inj u v (by rwa [old u,old v] at eq)
    intro i hi
    rcases mem_insert.mp hi with rfl|u
    · rw [step];exact m
    rw [old u];exact mem _ u


variable {T : Family} {R : Rows4} {g : Line → Shade} {u : Shade} {pool : Board}

private theorem single (valid : ValidRows T R) (fits : ∀ i, Fits g u (R i))
    {i : Fin 4} (m : (R i).card = 1) :
    support (R i) ∈ singles T g u ∧ R i = {support (R i)} := by
  obtain ⟨e,h⟩ := card_eq_one.mp m
  have he : e ∈ R i := h.symm ▸ mem_singleton_self e
  have eq : support (R i) = e := by simp [h,support]
  rw [eq]
  exact ⟨mem_filter.mpr ⟨valid.sub i he,(valid.rows i).size _ he,(fits i).2 _ he⟩,h⟩

private def label (R : Rows4) (i : Fin 4) : Request :=
  if (R i).card = 0 then .inr i else .inl (support (R i))

private theorem unique (valid : ValidRows T R) (fits : ∀ i, Fits g u (R i))
    {i j : Fin 4} (a : (R i).card ≤ 1) (b : (R j).card ≤ 1)
    (eq : label R i = label R j) : i = j := by
  by_cases hi : (R i).card = 0
  · by_cases hj : (R j).card = 0
    · simpa [label,hi,hj] using eq
    simp [label,hi,hj] at eq
  by_cases hj : (R j).card = 0
  · simp [label,hi,hj] at eq
  have eq' : support (R i) = support (R j) := by
    simpa [label,hi,hj] using eq
  have x := (single valid fits (show (R i).card = 1 by omega)).2
  have y := (single valid fits (show (R j).card = 1 by omega)).2
  have m : support (R i) ∈ R i :=
    (congrArg (fun A : Family => support (R i) ∈ A) x).mpr (mem_singleton_self _)
  have n : support (R i) ∈ R j :=
    (congrArg (fun A : Family => support (R i) ∈ A) y).mpr (mem_singleton.mpr eq')
  by_contra ne
  exact disjoint_left.mp (valid.apart i j ne) m n

theorem longPlan (valid : ValidRows T R) (lo : 8 ≤ mass R)
    (works : Works firstNine T g) (fits : ∀ i, Fits g u (R i))
    (cert : LongRobust T g u pool) : Nonempty (OddTwo.Plan firstNine T R) := by
  have hi (i) : (R i).card ≤ 4 := by
    have sub : support (R i) ⊆ firstNine := by
      intro x m
      obtain ⟨e,h,k⟩ := mem_biUnion.mp m
      exact (valid.rows i).inside e h k
    have := card_le_card sub
    rw [(valid.rows i).card,firstNine,card_map,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨_,l⟩ := bounds R lo hi
  obtain ⟨d,q,z,peak,hd,hq,hz,dd,qq,zz⟩ := peak_exists _ _ _ l
  let O (i) := options pool g (R i)
  have room (i) (m : i ∈ group R 2) : (group R 2).card ≤ (O i).card :=
    le_trans (hd.trans dd) (cert.doubles _ (valid.rows i) (valid.sub i) (fits i) (mem_filter.mp m).2)
  obtain ⟨f,inj,mem⟩ := reserve (group R 2) O room
  have sub : (group R 2).image f ⊆ pool := by
    intro x h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (mem i m)).1
  obtain ⟨U,up,us,uc⟩ := exists_subsuperset_card_eq sub (card_image_le.trans hd) (dd.trans cert.size)
  have subS : (group R 1).image (fun i => support (R i)) ⊆ singles T g u := by
    intro e h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact (single valid fits (mem_filter.mp m).2).1
  obtain ⟨S,sp,ss,sc⟩ := exists_subsuperset_card_eq subS (card_image_le.trans hq) (qq.trans cert.many)
  obtain ⟨Z,zp,_,zc⟩ := exists_subsuperset_card_eq (subset_univ (group R 0)) hz
    (by simpa only [card_univ,Fintype.card_fin] using zz)
  obtain ⟨V,good,apart⟩ := cert.tail d q z peak U us uc S ss sc Z zc
  have act (i) (h : (R i).card ≤ 1) : active S Z (label R i) ∧ row (label R i) = R i := by
    unfold label
    split
    · next e => exact ⟨zp (mem_filter.mpr ⟨mem_univ _,e⟩),(card_eq_zero.mp e).symm⟩
    next e =>
      have one : (R i).card = 1 := by omega
      exact ⟨sp (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,one⟩,rfl⟩),
        (single valid fits one).2.symm⟩
  let W (i) : Board := if (R i).card ≤ 1 then V (label R i)
    else if i ∈ group R 2 then {f i} else ∅
  have ok (i) : Good pool g (R i) (W i) := by
    unfold W
    split
    · next h =>
        obtain ⟨m,e⟩ := act i h
        have v := good _ m
        rw [e] at v
        refine ⟨?_,v.points,v.shades,v.quota⟩
        intro x hx
        obtain ⟨r,k⟩ := mem_filter.mp (v.sub hx)
        exact mem_filter.mpr ⟨(mem_sdiff.mp r).1,k⟩
    split
    · next h =>
        have two : (R i).card = 2 := (mem_filter.mp h).2
        refine ⟨singleton_subset_iff.mpr (mem i h),?_,?_,by rw [two,card_singleton]⟩
        · intro x hx y hy _
          exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
        · intro x hx y hy _
          exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    next h =>
      have ne : (R i).card ≠ 2 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact ⟨empty_subset _,by simp,by simp,by omega⟩
  have pick {i x} (m : x ∈ W i) :
      ((R i).card ≤ 1 ∧ x ∈ V (label R i) ∧ x ∉ U) ∨ (i ∈ group R 2 ∧ f i = x) := by
    unfold W at m
    split at m
    · next h =>
        have r := good _ (act i h).1
        exact Or.inl ⟨h,m,(mem_sdiff.mp (mem_filter.mp (r.sub m)).1).2⟩
    split at m
    · next h => exact Or.inr ⟨h,(mem_singleton.mp m).symm⟩
    exact (notMem_empty _ m).elim
  refine ⟨⟨g,u,W,works,fits,?_,fun i => (ok i).points,fun i => (ok i).shades,?_,
    fun i => (ok i).quota⟩⟩
  · intro i x m
    obtain ⟨h,spare,avoid⟩ := mem_filter.mp ((ok i).sub m)
    obtain ⟨pt,res,fresh⟩ := cert.free x h
    exact ⟨pt,res,spare,fun e em eq => avoid (mem_image.mpr ⟨e,em,eq⟩),fresh⟩
  intro i j x m k
  rcases pick m with ⟨a,r,s⟩|⟨a,v⟩ <;> rcases pick k with ⟨b,t,w⟩|⟨b,y⟩
  · exact unique valid fits a b (apart _ _ (act i a).1 (act j b).1 _ r t)
  · exact (s (up (mem_image.mpr ⟨j,b,y⟩))).elim
  · exact (w (up (mem_image.mpr ⟨i,a,v⟩))).elim
  exact inj a b (v.trans y.symm)

structure LongBranches (T : Family) (g : Line → Shade) (u : Shade) (pool : Board) : Prop where
  free : ∀ z ∈ pool, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
    ∀ e ∈ net firstNine T, z.1 ∈ e → g e ≠ z.2
  size : 4 ≤ pool.card
  many : 2 ≤ (singles T g u).card
  doubles : ∀ A, Row firstNine A → A ⊆ net firstNine T → Fits g u A →
    A.card = 2 → 4 ≤ (options pool g A).card
  check : ∀ d q z, LongPeak d q z →
    ∀ S ⊆ singles T g u, S.card = q → ∀ Z : Finset (Fin 4), Z.card = z →
    CellTree.Tree (Assignment pool g S Z) d ∅

theorem LongBranches.robust {T : Family} {g : Line → Shade} {u : Shade} {pool : Board}
    (b : LongBranches T g u pool) : LongRobust T g u pool := by
  refine ⟨b.free,b.size,b.many,b.doubles,?_⟩
  intro d q z p U _ m S s n Z k
  obtain ⟨W,⟨V,h,j⟩,disj⟩ := CellTree.quota _ (b.check d q z p S s n Z k) U m.le
  refine ⟨V,?_,j⟩
  intro a ha
  obtain ⟨good,sub⟩ := h a ha
  refine ⟨?_,good.points,good.shades,good.quota⟩
  intro x hx
  obtain ⟨mem,free⟩ := mem_filter.mp (good.sub hx)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,disjoint_left.mp disj (sub hx)⟩,free⟩

/-- Augment one row, ignoring its overlap with all other rows. -/
def MayAdd (T A : Family) : Prop :=
  ∃ e ∈ net firstNine T, e ⊆ firstNine ∧ e.card = 2 ∧ ∀ d ∈ A, Disjoint e d

theorem shortStep {A : Family} (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 3)
    (a : Row firstNine A) (small : A.card ≤ 2) : MayAdd T A := by
  let Y := firstNine \ support A
  have ys : 5 ≤ Y.card := by
    have bound := le_card_sdiff (support A) firstNine
    rw [a.card, show firstNine.card = 9 by decide +kernel] at bound
    exact (show 5 ≤ 9 - 2 * A.card by omega).trans bound
  let blocked := T.biUnion fun M => M.powersetCard 2
  have b : blocked.card ≤ 3 * T.card := by
    apply le_trans card_biUnion_le
    simp only [card_powersetCard]
    apply le_of_eq
    calc
      (∑ M ∈ T, M.card.choose 2) = ∑ _M ∈ T, (3 : ℕ) := sum_congr rfl fun M m => by rw [tri M m]; decide
      _ = 3 * T.card := by simp [Nat.mul_comm]
  have low : 10 ≤ (Y.powersetCard 2).card := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 ys
  obtain ⟨e,he,free⟩ := exists_mem_notMem_of_card_lt_card
    (show blocked.card < (Y.powersetCard 2).card by omega)
  obtain ⟨inside,two⟩ := mem_powersetCard.mp he
  have incl : e ⊆ firstNine := fun _ h => (mem_sdiff.mp (inside h)).1
  have onNet : e ∈ net firstNine T := by
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl,two⟩,?_⟩))
    exact fun M m sub' => free (mem_biUnion.mpr ⟨M,m,mem_powersetCard.mpr ⟨sub',two⟩⟩)
  exact ⟨e,onNet,incl,two,fun d m => disjoint_left.mpr fun _ hx hd =>
    (mem_sdiff.mp (inside hx)).2 (mem_biUnion.mpr ⟨d,m,hd⟩)⟩

def Done (T A : Family) (k : ℕ) : Prop := A.card = k ∨ A.card = 3 ∧ ¬ MayAdd T A

theorem reach {A : Family} (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 3)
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
    obtain ⟨B,h,b,t,done'⟩ := reach tri few row' (insert_subset m s) limit (by omega)
    exact ⟨B,(subset_insert _ _).trans h,b,t,done'⟩
  have : 3 ≤ A.card := by
    by_contra! h
    exact more (shortStep tri few a (by omega))
  exact ⟨A,Subset.rfl,a,s,Or.inr ⟨by omega,more⟩⟩
termination_by k - A.card
decreasing_by omega

def target (i : Fin 4) : ℕ := if i < 2 then 4 else 3

/-- No disjointness between the enlarged rows is requested. -/
def Table (T : Family) : Prop :=
  ∀ B : Rows4, (∀ i, Row firstNine (B i)) → (∀ i, B i ⊆ net firstNine T) →
    (∀ i, Done T (B i) (target i)) →
    ∃ (σ : Point ↪ Point) (f : Line → Shade) (v : Shade) (p : Board),
      firstNine.map σ = firstNine ∧ send σ T = T ∧ Works firstNine T f ∧
      LongBranches T f v p ∧ ∀ i, Fits (fun e => f (e.map σ)) v (B i)

theorem solve (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 3)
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
  choose B sub rows onNet done' using fun i => reach tri few (valid.rows i) (valid.sub i)
    (show target i ≤ 4 by unfold target; split <;> omega) (low i)
  obtain ⟨σ,f,v,p,sy,st,works,cert,fits⟩ := tab B rows onNet done'
  have moved : mass (fun i => send σ (R i)) = mass R := by simp only [mass,send_size]
  have ret : Nonempty (OddTwo.Plan (firstNine.map σ) (send σ T) (fun i => send σ (R i))) := by
    rw [sy,st]
    exact longPlan (moveValid valid sy st) (by rw [moved]; exact lo) works
      (fun i => pushFits ((fits i).restrictRows (sub i))) cert.robust
  obtain ⟨D⟩ := ret
  exact D.pull

/-- A root can be treated by a table or separately in the remaining short-third-row cases. -/
def Part (d : ℕ) (T : Family) : Prop :=
  ∀ R : Rows4, ValidRows T R → Antitone (fun i => (R i).card) → mass R = d →
  (R 2).card ≤ 3 → Nonempty (OddTwo.Plan firstNine T R)

/-- A direct geometric proof can use the actual space and the ordering of its anchors. -/
def Other (t0 : ℕ) (T : Family) : Prop :=
  ∀ {F : Family} {L : Line}, Quad F L → count F 3 = t0 → (outer F L).card = 3 →
    ∀ (P : Order4 F L) (σ : Point ↪ Point), (outside L).map σ = firstNine →
      send σ (outer F L) = T → ∀ R : Rows4, (∀ i, R i = send σ (P.R i)) →
      ValidRows T R → Antitone (fun i => (R i).card) → mass R = t0 - 3 →
      (R 2).card ≤ 3 → Colorable F ∨ Nonempty (OddTwo.Plan firstNine T R)

theorem closeBy {t0 : ℕ} (lo : 11 ≤ t0) (hi : t0 ≤ 16)
    (bank : ∀ t ∈ c3, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) → T.card = 3 →
      Table T ∨ Other t0 T) : AtCross t0 3 := by
  intro F L S total n meeting
  have stage := retainCross (stage3 S) n (colliding meeting)
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have size (i : Fin 4) : (R i).card = r F L (P.anchor i).val := by
    unfold R
    rw [send_size,P.size S]
  have cnt : mass R = (Anc F L).card := by
    have eq : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
      refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
        (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
      exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
    have tally : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    exact eq.trans tally
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  have tally := S.tally
  have sorted : Antitone (fun i => (R i).card) := by
    intro i j ij
    simp only [size]
    exact P.sorted ij

  have three : (send σ (outer F L)).card = 3 := by rw [send_size,n]
  have mm : mass R = t0 - 3 := by omega
  by_cases short : (R 2).card ≤ 3
  · by_contra fail
    have valid : ValidRows (send σ (outer F L)) R := ⟨rows,sub,dis⟩
    have lift : Nonempty (OddTwo.Plan ((outside L).map σ) (send σ (outer F L)) R) := by
      rw [y]
      rcases bank t g _ ls tr three with tab|alt
      · exact solve tr three.le valid sorted (by omega) short tab
      exact (alt S total n P σ y rfl R (fun _ => rfl) valid sorted mm short).resolve_left fail
    obtain ⟨D⟩ := lift
    obtain ⟨D'⟩ := OddTwo.Plan.pull (A := P.R) (σ := σ) D
    exact fail (D'.finish S)
  have u : (R 0).card ≤ 4 := by
    rw [size]
    exact (S.row _ (P.anchor 0).property).1
  have a : (R 1).card ≤ (R 0).card := sorted (by decide : (0 : Fin 4) ≤ 1)
  have b : (R 2).card ≤ (R 1).card := sorted (by decide : (1 : Fin 4) ≤ 2)
  unfold mass at mm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at mm
  change (R 0).card + (R 1).card + (R 2).card + (R 3).card = t0 - 3 at mm
  apply S.threeFull (by omega) P (R 3).card (by omega)
  intro i
  have eq : (P.R i).card = (R i).card := by unfold R; rw [send_size]
  rw [eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    split <;> omega

theorem close {t0 : ℕ} (lo : 11 ≤ t0) (hi : t0 ≤ 16)
    (bank : ∀ t ∈ c3, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) → T.card = 3 →
      Table T ∨ Part (t0-3) T) : AtCross t0 3 := by
  apply closeBy lo hi
  intro t ht T ls tri three
  rcases bank t ht T ls tri three with tab|alt
  · exact Or.inl tab
  right
  intro F L S countF out P σ sy st R eq valid ord mm short
  exact Or.inr (alt R valid ord mm short)

end EFL13M33Three.QuadNine.OddThree.LongRows
