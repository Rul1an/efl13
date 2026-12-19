module
public import EFL13.M33Three.ReciprocalTwoBatchMini57Bridge
public import EFL13.M33Three.ReciprocalTwoBatchMono39
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree
open Finset LL Mono39
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000

def Peak (d q z : ℕ) : Prop :=
  (d,q,z) ∈ ([(0,1,2),(0,2,1),(1,0,2),(1,3,0),(2,1,1),
                (2,2,0),(3,0,1),(3,1,0),(4,0,0)] : List (ℕ × ℕ × ℕ))

def group (R : Rows4) (n : ℕ) : Finset (Fin 4) := univ.filter (fun i => (R i).card = n)

private theorem bounds (R : Rows4) (lo : 5 ≤ mass R) (hi : ∀ i, (R i).card ≤ 4) :
    (group R 2).card + (group R 1).card + (group R 0).card ≤ 4 ∧
    2*(group R 2).card + 3*(group R 1).card + 4*(group R 0).card ≤ 11 := by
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

private theorem peak_exists (a b c : ℕ) (p : a+b+c ≤ 4) (l : 2*a+3*b+4*c ≤ 11) :
    ∃ d q z, Peak d q z ∧ a ≤ d ∧ b ≤ q ∧ c ≤ z ∧ d ≤ 4 ∧ q ≤ 3 ∧ z ≤ 4 := by
  by_cases hc : c = 2
  · by_cases hb : b = 0
    · exact ⟨1,0,2,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨0,1,2,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hc' : c = 1
  · by_cases hb : b = 0
    · exact ⟨3,0,1,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases hb' : b = 1
    · exact ⟨2,1,1,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨0,2,1,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hb : b = 0
  · exact ⟨4,0,0,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hb' : b = 1
  · exact ⟨3,1,0,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hb'' : b = 2
  · exact ⟨2,2,0,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨1,3,0,by unfold Peak; decide,by omega,by omega,by omega,by omega,by omega,by omega⟩

abbrev Request := Sum Line (Fin 4)
def row : Request → Family
  | .inl e => {e}
  | .inr _ => ∅
def active (S : Family) (Z : Finset (Fin 4)) : Request → Prop
  | .inl e => e ∈ S
  | .inr i => i ∈ Z
def singles (T : Family) (g : Line → Shade) (u : Shade) : Family :=
  (net firstNine T).filter (fun e => e.card = 2 ∧ g e ≠ u)
def options (pool : Board) (g : Line → Shade) (A : Family) : Board :=
  pool.filter (fun z => z.1 ∉ support A ∧ z.2 ∉ A.image g)

structure Good (pool : Board) (g : Line → Shade) (A : Family) (W : Board) : Prop where
  sub : W ⊆ options pool g A
  points : Set.InjOn Prod.fst (↑W : Set Cell)
  shades : Set.InjOn Prod.snd (↑W : Set Cell)
  quota : 5 ≤ 2*A.card + W.card

structure Robust (T : Family) (g : Line → Shade) (u : Shade) (pool : Board) : Prop where
  free : ∀ z ∈ pool, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
    ∀ e ∈ net firstNine T, z.1 ∈ e → g e ≠ z.2
  size : 4 ≤ pool.card
  many : 3 ≤ (singles T g u).card
  doubles : ∀ A, Row firstNine A → A ⊆ net firstNine T → Fits g u A →
    A.card = 2 → 4 ≤ (options pool g A).card
  tail : ∀ d q z, Peak d q z →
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

theorem plan (valid : ValidRows T R) (lo : 5 ≤ mass R)
    (works : Works firstNine T g) (fits : ∀ i, Fits g u (R i))
    (cert : Robust T g u pool) : Nonempty (OddTwo.Plan firstNine T R) := by
  have hi (i) : (R i).card ≤ 4 := by
    have sub : support (R i) ⊆ firstNine := by
      intro x m
      obtain ⟨e,h,k⟩ := mem_biUnion.mp m
      exact (valid.rows i).inside e h k
    have := card_le_card sub
    rw [(valid.rows i).card,firstNine,card_map,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨p,l⟩ := bounds R lo hi
  obtain ⟨d,q,z,peak,hd,hq,hz,dd,qq,zz⟩ := peak_exists _ _ _ p l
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

end EFL13M33Three.QuadNine.OddThree
