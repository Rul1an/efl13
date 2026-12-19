module
public import EFL13.M33Three.QuadNineRoom
public import EFL13.M33Three.QuadNinePointTwo
public import EFL13.M33Three.QuadNineTriNormal
@[expose] public section
namespace EFL13M33Three.QuadNine.OddTwo
open Finset LL EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer deg)
open Tri (Rows total)
set_option maxHeartbeats 3200000
variable {F T : Family} {L Y : Line} {A : Rows} {n : ℕ}

abbrev root := Cells.model Cells.left3

structure Standard (n : ℕ) (A : Rows) : Prop where
  matchings : ∀ i, Row firstNine (A i)
  across : ∀ i, A i ⊆ net firstNine root
  apart : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  sorted : Antitone (fun i => (A i).card)
  mass : total A = n

/-- All four rows receive disjoint subsets of the free point-colour cells. -/
structure Plan (Y : Line) (T : Family) (A : Rows) where
  ink : Line → Shade
  u : Shade
  W : Fin 4 → Board
  works : Works Y T ink
  fits : ∀ i, Fits ink u (A i)
  valid : ∀ i, ∀ z ∈ W i, z.1 ∈ Y ∧ z.2 ≠ u ∧ z.1 ∉ support (A i) ∧
    (∀ e ∈ A i, ink e ≠ z.2) ∧ (∀ e ∈ net Y T, z.1 ∈ e → ink e ≠ z.2)
  points : ∀ i, Set.InjOn Prod.fst (↑(W i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(W i) : Set Cell)
  separate : ∀ i j, ∀ z ∈ W i, z ∈ W j → i = j
  quota : ∀ i, 5 ≤ 2*(A i).card + (W i).card

theorem Plan.finish {P : Order4 F L}
    (D : Plan (outside L) (outer F L) P.R) (S : Quad F L) : Colorable F := by
  have fits (a) (ha : a ∈ L) : Fits D.ink D.u (pairsAt F L a) := by
    rw [← Tri.asRow P ha]
    exact D.fits _
  have patch : Patch F L (baseInk L D.ink D.u) (fun a => D.W (P.index a)) := by
    refine ⟨?_,fun a _ => D.points _,fun a _ => D.shades _,?_,?_⟩
    · intro a ha z m
      obtain ⟨hx,res,sp,off,free⟩ := D.valid _ z m
      rw [Tri.asRow P ha] at sp off
      have xl := (mem_sdiff.mp hx).2
      refine ⟨S.spoke ha hx sp,?_⟩
      intro conflict
      rcases mem_union.mp conflict with left|right
      · obtain ⟨M,h,eq⟩ := mem_image.mp left
        obtain ⟨hm,am⟩ := mem_thru.mp h
        have e := low_inj eq
        by_cases ml : M = L
        · simp only [ml,↓reduceIte] at e
          exact res e.symm
        · simp only [ml,↓reduceIte] at e
          exact off _ (hitAnchor hm ml ha am) e
      · obtain ⟨M,h,eq⟩ := mem_image.mp right
        obtain ⟨hm,xm⟩ := mem_thru.mp h
        have ne : M ≠ L := fun e => xl (e ▸ xm)
        have e := low_inj eq
        simp only [ne,↓reduceIte] at e
        exact free _ (S.onNet hm ne) (mem_sdiff.mpr ⟨xm,xl⟩) e
    · exact fun _ ha _ hb z m k => P.unique ha hb (D.separate _ _ z m k)
    · intro a ha
      have d := D.quota (P.index a)
      rw [Tri.asRow P ha,S.pairCount] at d
      exact d
  exact patch.complete S.g S.hl S.four (S.shelfPaint D.ink D.u D.works fits)

theorem Plan.pull {σ : Point ↪ Point}
    (D : Plan (Y.map σ) (send σ T) (fun i => send σ (A i))) :
    Nonempty (Plan Y T A) := by
  let f := Equiv.ofBijective σ ⟨σ.injective,Finite.surjective_of_injective σ.injective⟩
  let g (z : Cell) : Cell := (f.symm z.1,z.2)
  have ginj : Function.Injective g := fun _ _ e =>
    Prod.ext (f.symm.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have inv (x : Point) : f.symm (σ x) = x := f.symm_apply_apply x
  refine ⟨⟨fun e => D.ink (e.map σ),D.u,fun i => (D.W i).image g,
    pullWorks D.works,fun i => pullFits (D.fits i),?_,?_,?_,?_,?_⟩⟩
  · intro i z m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨y,res,sp,row,star⟩ := D.valid i v h
    obtain ⟨x,hx,eq⟩ := mem_map.mp y
    have fst : (g v).1 = x := by change f.symm v.1 = x; rw [← eq,inv]
    rw [fst]
    refine ⟨hx,res,fun t => sp (eq ▸ (support_send σ (A i) x).mpr t),?_,?_⟩
    · exact fun e m => row _ (mem_image_of_mem (fun v : Line => v.map σ) m)
    · exact fun e he m => star _ (inNet_send σ he) (mem_map.mpr ⟨x,m,eq⟩)
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (D.points i h t (f.symm.injective eq))
  · intro i z m w n eq
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    exact congrArg g (D.shades i h t eq)
  · intro i j z m k
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,eq⟩ := mem_image.mp k
    exact D.separate i j v h (ginj eq ▸ t)
  · intro i
    have lim := D.quota i
    rw [send_size] at lim
    rw [card_image_of_injective _ ginj]
    exact lim

def Cover (n : ℕ) := ∀ A : Rows, Standard n A → Nonempty (Plan firstNine root A)

theorem close (S : Quad F L) (two : (outer F L).card = 2)
    (crossing : Crossing F L) (num : count F 3 = n + 2) (cover : Cover n) :
    Colorable F := by
  obtain ⟨M,m,N,k,ne,cross⟩ := crossing
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp cross
  have high : 2 ≤ deg (outer F L) x := one_lt_card.mpr
    ⟨M,mem_thru.mpr ⟨m,hx⟩,N,mem_thru.mpr ⟨k,hx'⟩,ne⟩
  obtain ⟨σ,sy,_,st⟩ := S.pivotTwo two high
  obtain ⟨P⟩ := S.order
  have std : Standard n (fun i => send σ (P.R i)) := by
    refine ⟨fun i => sy ▸ (P.edge S i).sendTo σ,?_,
      fun i j ne => send_apart σ (P.apart S ne),?_,?_⟩
    · intro i e h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      rw [← sy,show root = send σ (outer F L) from st.symm]
      exact inNet_send σ (S.onRows P i hv)
    · intro i j le
      simp only [send_size,P.size S]
      exact P.sorted le
    · simp only [total,send_size,← P.mass S]
      have := S.tally
      omega
  have lift : Nonempty (Plan ((outside L).map σ) (send σ (outer F L))
      (fun i => send σ (P.R i))) := by rw [sy,st];exact cover _ std
  obtain ⟨D⟩ := lift
  obtain ⟨D'⟩ := D.pull
  exact D'.finish S

/-- A fixed palette may use any centre colour. The missing cells may be
    a strict subset of the true vacancies in the net. -/
structure Template where
  ink : Line → Shade
  u : Shade
  pool : Board
  works : Works firstNine root ink
  free : ∀ z ∈ pool, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
    ∀ e ∈ net firstNine root, z.1 ∈ e → ink e ≠ z.2

def Template.options (H : Template) (R : Family) : Board :=
  H.pool.filter (fun z => z.1 ∉ support R ∧ z.2 ∉ R.image H.ink)

def Template.accepts (H : Template) (d : ℕ) (R : Family) : Prop :=
  Fits H.ink H.u R ∧ (R.card = 2 → d ≤ (H.options R).card)

structure Allocation (H : Template) (A : Rows) (W : Fin 4 → Board) : Prop where
  sub : ∀ i, W i ⊆ H.options (A i)
  points : ∀ i, Set.InjOn Prod.fst (↑(W i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(W i) : Set Cell)
  separate : ∀ i j, ∀ z ∈ W i, z ∈ W j → i = j
  quota : ∀ i, 5 ≤ 2*(A i).card + (W i).card

def Robust (n d : ℕ) (H : Template) :=
  ∀ A : Rows, Standard n A → (∀ i, H.accepts d (A i)) → ∃ W, Allocation H A W

variable {ι : Type} [DecidableEq ι]

/-- At fixed first two rows, the two remaining losses may be bounded
    separately. Direct hits are allowed for the exceptional pairs. -/
def Survives (W C D : Finset ι) : Prop :=
  (W \ C).card + (W \ D).card < W.card ∨ (W ∩ C ∩ D).Nonempty

theorem survives_hit {W C D : Finset ι} (h : Survives W C D) :
    (W ∩ C ∩ D).Nonempty := by
  rcases h with low|hit
  · by_contra fail
    have sub : W ⊆ (W \ C) ∪ (W \ D) := by
      intro i m
      by_cases c : i ∈ C
      · exact mem_union_right _ (mem_sdiff.mpr ⟨m,fun d =>
          fail ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨m,c⟩,d⟩⟩⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,c⟩)
    exact (not_lt_of_ge ((card_le_card sub).trans (card_union_le _ _))) low
  exact hit

theorem Standard.move (std : Standard n A) {σ : Point ↪ Point}
    (sy : firstNine.map σ = firstNine) (st : send σ root = root) :
    Standard n (fun i => send σ (A i)) := by
  refine ⟨?_,?_,fun i j ne => send_apart σ (std.apart i j ne),?_,?_⟩
  · intro i
    exact sy ▸ (std.matchings i).sendTo σ
  · intro i e m
    obtain ⟨v,h,rfl⟩ := mem_image.mp m
    have t := inNet_send σ (std.across i h)
    rwa [st,sy] at t
  · intro i j le
    simp only [send_size]
    exact std.sorted le
  simpa only [total,send_size] using std.mass

/-- Each certificate index names a palette and an automorphism of the two
    triples. The same palette need only be proved robust once. -/
theorem weighted {d : ℕ} (H : ι → Template) (p : ι → (Point ↪ Point))
    (sy : ∀ j, firstNine.map (p j) = firstNine) (st : ∀ j, send (p j) root = root)
    (robust : ∀ j, Robust n d (H j))
    (tickets : Family → Finset ι)
    (ok : ∀ R, Row firstNine R → R ⊆ net firstNine root →
      ∀ j ∈ tickets R, (H j).accepts d (send (p j) R))
    (loss : ∀ A : Rows, Standard n A →
      Survives (tickets (A 0) ∩ tickets (A 1)) (tickets (A 2)) (tickets (A 3))) :
    Cover n := by
  intro A std
  obtain ⟨j,hj⟩ := survives_hit (loss A std)
  simp only [mem_inter] at hj
  have good (i : Fin 4) : (H j).accepts d (send (p j) (A i)) := by
    apply ok _ (std.matchings i) (std.across i)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact hj.1.1.1
    · exact hj.1.1.2
    · exact hj.1.2
    exact hj.2
  obtain ⟨W,alloc⟩ := robust j _ (std.move (sy j) (st j)) good
  have drawn : Nonempty (Plan firstNine root (fun i => send (p j) (A i))) := by
    refine ⟨⟨(H j).ink,(H j).u,W,(H j).works,fun i => (good i).1,?_,
      alloc.points,alloc.shades,alloc.separate,alloc.quota⟩⟩
    intro i z m
    obtain ⟨slot,spare,avoid⟩ := mem_filter.mp (alloc.sub i m)
    obtain ⟨inY,res,off⟩ := (H j).free z slot
    exact ⟨inY,res,spare,fun e em eq => avoid (mem_image.mpr ⟨e,em,eq⟩),off⟩
  have lift : Nonempty (Plan (firstNine.map (p j)) (send (p j) root)
      (fun i => send (p j) (A i))) := by rw [sy,st];exact drawn
  obtain ⟨D⟩ := lift
  exact D.pull


def doubles (A : Rows) := univ.filter (fun i => (A i).card = 2)

/-- The only remaining rows which need nontrivial matchings have size 0 or 1. -/
structure Tail (H : Template) (A : Rows) (U : Board) (V : Fin 4 → Board) : Prop where
  sub : ∀ i, V i ⊆ H.options (A i) \ U
  points : ∀ i, Set.InjOn Prod.fst (↑(V i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(V i) : Set Cell)
  separate : ∀ i j, ∀ z ∈ V i, z ∈ V j → i = j
  quota : ∀ i, (A i).card ≤ 1 → 5 ≤ 2*(A i).card + (V i).card

/-- A forbidden set for the double rows may depend on the singleton rows.
    Its cells are still available to the empty and singleton rows. -/
def TailCover (n d : ℕ) (H : Template) : Prop :=
  ∀ A : Rows, Standard n A → (∀ i, (A i).card = 1 → Fits H.ink H.u (A i)) →
    ∃ B : Board, B.card + (doubles A).card ≤ d ∧
      ∀ U ⊆ H.pool \ B, U.card = (doubles A).card → ∃ V, Tail H A U V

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

theorem robust_of_tail {d : ℕ} {H : Template} (cert : TailCover n d H) : Robust n d H := by
  intro A std accepted
  obtain ⟨B,limit,rest⟩ := cert A std (fun i _ => (accepted i).1)
  let O (i) := H.options (A i) \ B
  have room (i) (hi : i ∈ doubles A) : (doubles A).card ≤ (O i).card := by
    have len : (A i).card = 2 := (mem_filter.mp hi).2
    have enough := (accepted i).2 len
    have sub : H.options (A i) ⊆ B ∪ O i := by
      intro z m
      exact mem_union.mpr (or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨m,h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨f,inj,mem⟩ := reserve (doubles A) O room
  have sub : (doubles A).image f ⊆ H.pool \ B := by
    intro z hz
    obtain ⟨i,h,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_sdiff.mp (mem i h)
    exact mem_sdiff.mpr ⟨(mem_filter.mp u).1,v⟩
  obtain ⟨V,tail⟩ := rest _ sub (card_image_of_injOn inj)
  let W (i) : Board := if i ∈ doubles A then {f i} else V i
  have pick {i z} (m : z ∈ W i) :
      (i ∈ doubles A ∧ f i = z) ∨ (z ∈ V i ∧ z ∉ (doubles A).image f) := by
    unfold W at m
    split at m
    · next h => exact Or.inl ⟨h,(mem_singleton.mp m).symm⟩
    exact Or.inr ⟨m,(mem_sdiff.mp (tail.sub i m)).2⟩
  refine ⟨W,?_,?_,?_,?_,?_⟩
  · intro i z m
    rcases pick m with ⟨h,rfl⟩|⟨h,_⟩
    · exact (mem_sdiff.mp (mem i h)).1
    exact (mem_sdiff.mp (tail.sub i h)).1
  · intro i
    unfold W
    split
    · intro z hz w hw _
      exact (mem_singleton.mp hz).trans (mem_singleton.mp hw).symm
    exact tail.points i
  · intro i
    unfold W
    split
    · intro z hz w hw _
      exact (mem_singleton.mp hz).trans (mem_singleton.mp hw).symm
    exact tail.shades i
  · intro i j z m k
    rcases pick m with ⟨a,u⟩|⟨a,u⟩ <;> rcases pick k with ⟨b,v⟩|⟨b,v⟩
    · exact inj a b (u.trans v.symm)
    · exact (v (mem_image.mpr ⟨i,a,u⟩)).elim
    · exact (u (mem_image.mpr ⟨j,b,v⟩)).elim
    exact tail.separate i j z a b
  intro i
  unfold W
  split
  · next h =>
      have two : (A i).card = 2 := (mem_filter.mp h).2
      rw [two,card_singleton]
  next h =>
    have ne : (A i).card ≠ 2 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    by_cases small : (A i).card ≤ 1
    · exact tail.quota i small
    omega

def Later (A B : Family) (m : ℕ) (R : Family) : Prop :=
  Row firstNine R ∧ R ⊆ net firstNine root ∧ R.card = m ∧ Disjoint A R ∧ Disjoint B R

/-- Only maxima over one further row are needed for each pair of long rows. -/
def PairBudget (n : ℕ) (tickets : Family → Finset ι) : Prop :=
  ∀ A B : Family, Row firstNine A → Row firstNine B →
    A ⊆ net firstNine root → B ⊆ net firstNine root → Disjoint A B →
    ∀ c d : ℕ, B.card ≤ A.card → c ≤ B.card → d ≤ c → A.card + B.card + c + d = n →
    let W := tickets A ∩ tickets B
    ∃ x y : ℕ, x + y < W.card ∧
      (∀ R, Later A B c R → (W \ tickets R).card ≤ x) ∧
      (∀ R, Later A B d R → (W \ tickets R).card ≤ y)

theorem PairBudget.survives {tickets : Family → Finset ι} (h : PairBudget n tickets)
    (A : Rows) (s : Standard n A) :
    Survives (tickets (A 0) ∩ tickets (A 1)) (tickets (A 2)) (tickets (A 3)) := by
  obtain ⟨x,y,lt,bx,by'⟩ := h (A 0) (A 1) (s.matchings 0) (s.matchings 1)
    (s.across 0) (s.across 1) (s.apart 0 1 (by decide)) (A 2).card (A 3).card
    (s.sorted (by decide : (0 : Fin 4) ≤ 1)) (s.sorted (by decide : (1 : Fin 4) ≤ 2))
    (s.sorted (by decide : (2 : Fin 4) ≤ 3)) s.mass
  exact Or.inl (lt_of_le_of_lt (Nat.add_le_add
    (bx _ ⟨s.matchings 2,s.across 2,rfl,s.apart 0 2 (by decide),s.apart 1 2 (by decide)⟩)
    (by' _ ⟨s.matchings 3,s.across 3,rfl,s.apart 0 3 (by decide),s.apart 1 3 (by decide)⟩)) lt)

theorem close57 (S : Quad F L) (two : (outer F L).card = 2)
    (crossing : Crossing F L) (num : count F 3 = 8)
    (H : ι → Template) (p : ι → (Point ↪ Point))
    (sy : ∀ j, firstNine.map (p j) = firstNine) (st : ∀ j, send (p j) root = root)
    (tail : ∀ j, TailCover 6 4 (H j))
    (tickets : Family → Finset ι)
    (ok : ∀ R, Row firstNine R → R ⊆ net firstNine root →
      ∀ j ∈ tickets R, (H j).accepts 4 (send (p j) R))
    (budget : PairBudget 6 tickets) : Colorable F :=
  close (n:=6) S two crossing num
    (weighted H p sy st (fun j => robust_of_tail (tail j)) tickets ok budget.survives)


end EFL13M33Three.QuadNine.OddTwo
