module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeLong
public import Mathlib.Data.Finset.Sum
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows
open Finset LL
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- A matching in the pool of free point-colour cells. -/
structure FiveCells (pool A : Board) : Prop where
  sub : A ⊆ pool
  size : 5 ≤ A.card
  points : Set.InjOn Prod.fst (↑A : Set Cell)
  shades : Set.InjOn Prod.snd (↑A : Set Cell)

/-- The two requested singletons may coincide. One entire cell may be lost. -/
def TwinTest (T : Family) (g : Line → Shade) (u : Shade) (pool : Board) : Prop :=
  ∀ e ∈ singles T g u, ∀ f ∈ singles T g u, ∀ x ∈ pool,
    ∃ A B, FiveCells pool A ∧ FiveCells pool B ∧ Disjoint A B ∧ x ∉ A ∧ x ∉ B ∧
      3 ≤ (options A g {e}).card ∧ 3 ≤ (options B g {f}).card

variable {T S : Family} {g : Line → Shade} {u : Shade} {pool : Board} {Z : Finset (Fin 4)}

private theorem requestEdge (many : 2 ≤ (singles T g u).card) (sub : S ⊆ singles T g u)
    (a : Request) (ha : active S Z a) :
    ∃ e ∈ singles T g u, ∀ A, FiveCells pool A → 3 ≤ (options A g {e}).card →
      ∃ W, Good pool g (row a) W ∧ W ⊆ A := by
  cases a with
  | inl e =>
    refine ⟨e,sub ha,?_⟩
    intro A m k
    have le : options A g {e} ⊆ A := filter_subset _ _
    refine ⟨options A g {e},⟨?_,?_,?_,?_⟩,le⟩
    · intro z hz
      exact mem_filter.mpr ⟨m.sub (le hz),(mem_filter.mp hz).2⟩
    · exact fun _ h _ j => m.points (le h) (le j)
    · exact fun _ h _ j => m.shades (le h) (le j)
    · change 5 ≤ 2*({e} : Family).card + (options A g {e}).card
      rw [card_singleton]
      omega
  | inr i =>
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (singles T g u).card by omega)
    refine ⟨e,he,?_⟩
    intro A m _
    refine ⟨A,⟨?_,m.points,m.shades,?_⟩,Subset.rfl⟩
    · simpa [row,options,support] using m.sub
    · simpa [row] using m.size

/-- After avoiding one cell, a second deletion hits at most one matching. -/
private theorem twoBoards (size : 4 ≤ pool.card) (many : 2 ≤ (singles T g u).card)
    (test : TwinTest T g u pool) (sub : S ⊆ singles T g u)
    (a b : Request) (ha : active S Z a) (hb : active S Z b) (dead : Board) :
    ∃ X Y, Good pool g (row a) X ∧ Good pool g (row b) Y ∧ Disjoint X Y ∧
      (dead.card ≤ 1 → Disjoint X dead ∧ Disjoint Y dead) ∧
      (dead.card ≤ 2 → Disjoint X dead ∨ Disjoint Y dead) := by
  obtain ⟨e,he,left⟩ := requestEdge (pool := pool) many sub a ha
  obtain ⟨f,hf,right⟩ := requestEdge (pool := pool) many sub b hb
  let D := dead ∩ pool
  have pick : ∃ x ∈ pool, (D.erase x).card ≤ dead.card - 1 := by
    by_cases h : D.Nonempty
    · obtain ⟨x,hx⟩ := h
      refine ⟨x,(mem_inter.mp hx).2,?_⟩
      rw [card_erase_of_mem hx]
      have le : D.card ≤ dead.card := card_le_card inter_subset_left
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < pool.card by omega)
    exact ⟨x,hx,by rw [not_nonempty_iff_eq_empty.mp h]; simp⟩
  obtain ⟨x,hx,cut⟩ := pick
  obtain ⟨A,B,ma,mb,apart,xa,xb,ea,fb⟩ := test e he f hf x hx
  obtain ⟨X,gx,sx⟩ := left A ma ea
  obtain ⟨Y,gy,sy⟩ := right B mb fb
  have dx {v} (h : v ∈ X) (k : v ∈ dead) : v ∈ D.erase x :=
    mem_erase.mpr ⟨fun eq => xa (eq ▸ sx h),mem_inter.mpr ⟨k,ma.sub (sx h)⟩⟩
  have dy {v} (h : v ∈ Y) (k : v ∈ dead) : v ∈ D.erase x :=
    mem_erase.mpr ⟨fun eq => xb (eq ▸ sy h),mem_inter.mpr ⟨k,mb.sub (sy h)⟩⟩
  have separate : Disjoint X Y := disjoint_left.mpr fun _ h k =>
    disjoint_left.mp apart (sx h) (sy k)
  refine ⟨X,Y,gx,gy,separate,?_,?_⟩
  · intro one
    have no : D.erase x = ∅ := card_eq_zero.mp (by omega)
    exact ⟨disjoint_left.mpr fun _ h k => (notMem_empty _ (no ▸ dx h k)),
           disjoint_left.mpr fun _ h k => (notMem_empty _ (no ▸ dy h k))⟩
  intro two
  by_cases ok : Disjoint X dead
  · exact Or.inl ok
  obtain ⟨v,hv,kv⟩ := not_disjoint_iff.mp ok
  right
  apply disjoint_left.mpr
  intro w hw kw
  have eq := card_le_one.mp (show (D.erase x).card ≤ 1 by omega) v (dx hv kv) w (dy hw kw)
  exact disjoint_left.mp separate hv (eq.symm ▸ hw)

private theorem peakBounds {d q z : ℕ} (peak : LongPeak d q z) :
    q + z ≤ 2 ∧ (q + z = 2 → d ≤ 1) ∧ (q + z = 1 → d ≤ 2) := by
  simp only [LongPeak,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at peak
  rcases peak with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

/-- One oriented matching test per basis word implies all six demand patterns. -/
theorem twinCheck (size : 4 ≤ pool.card) (many : 2 ≤ (singles T g u).card)
    (test : TwinTest T g u pool) {d q z : ℕ} (peak : LongPeak d q z)
    (sub : S ⊆ singles T g u) (ns : S.card = q) (nz : Z.card = z) :
    CellTree.Tree (Assignment pool g S Z) d ∅ := by
  apply (CellTree.exactTree _ _ _).mpr
  intro dead bound
  rw [empty_union]
  let R : Finset Request := S.disjSum Z
  have act (a : Request) : active S Z a ↔ a ∈ R := by
    cases a <;> simp [active,R]
  have count : R.card = q + z := by rw [show R = S.disjSum Z from rfl,card_disjSum,ns,nz]
  obtain ⟨hi,twice,once⟩ := peakBounds peak
  rcases (show R.card = 0 ∨ R.card = 1 ∨ R.card = 2 by omega) with none|one|two
  · have no (a : Request) (h : active S Z a) : False :=
      notMem_empty _ ((card_eq_zero.mp none) ▸ (act a).mp h)
    exact ⟨∅,⟨fun _ => ∅,fun a h => (no a h).elim,fun a _ h => (no a h).elim⟩,
      disjoint_empty_left _⟩
  · obtain ⟨a,eq⟩ := card_eq_one.mp one
    have ha : active S Z a := (act a).mpr (by rw [eq]; exact mem_singleton_self _)
    have only (r) (h : active S Z r) : r = a :=
      mem_singleton.mp (eq ▸ (act r).mp h)
    obtain ⟨X,Y,gx,gy,_,_,oneFree⟩ := twoBoards size many test sub a a ha ha dead
    have available : ∃ W, Good pool g (row a) W ∧ Disjoint W dead := by
      rcases oneFree (by omega) with x|y
      · exact ⟨X,gx,x⟩
      exact ⟨Y,gy,y⟩
    obtain ⟨W,good,free⟩ := available
    refine ⟨W,⟨fun _ => W,?_,?_⟩,free⟩
    · intro r hr
      rw [only r hr]
      exact ⟨good,Subset.rfl⟩
    intro i j h k _ _ _
    exact (only i h).trans (only j k).symm
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have ha : active S Z a := (act a).mpr (by rw [eq]; simp)
  have hb : active S Z b := (act b).mpr (by rw [eq]; simp)
  have either (r) (h : active S Z r) : r = a ∨ r = b := by
    simpa only [eq,mem_insert,mem_singleton] using (act r).mp h
  obtain ⟨X,Y,gx,gy,apart,both,_⟩ := twoBoards size many test sub a b ha hb dead
  let V (r : Request) := if r = a then X else Y
  have va : V a = X := ite_eq_left rfl
  have vb : V b = Y := ite_eq_right ne.symm
  refine ⟨X ∪ Y,⟨V,?_,?_⟩,disjoint_union_left.mpr (both (by omega))⟩
  · intro r hr
    rcases either r hr with rfl|rfl
    · rw [va]
      exact ⟨gx,subset_union_left⟩
    rw [vb]
    exact ⟨gy,subset_union_right⟩
  intro i j h k x m n
  rcases either i h with rfl|rfl <;> rcases either j k with rfl|rfl
  · rfl
  · exact (disjoint_left.mp apart (va ▸ m) (vb ▸ n)).elim
  · exact (disjoint_left.mp apart (va ▸ n) (vb ▸ m)).elim
  rfl

theorem ofTwin (free : ∀ z ∈ pool, z.1 ∈ firstNine ∧ z.2 ≠ u ∧
      ∀ e ∈ net firstNine T, z.1 ∈ e → g e ≠ z.2)
    (size : 4 ≤ pool.card) (many : 2 ≤ (singles T g u).card)
    (doubles : ∀ A, Row firstNine A → A ⊆ net firstNine T → Fits g u A →
      A.card = 2 → 4 ≤ (options pool g A).card)
    (test : TwinTest T g u pool) : LongBranches T g u pool :=
  ⟨free,size,many,doubles,fun _ _ _ h _ sub n _ k => twinCheck size many test h sub n k⟩

/-- Each live bit indexes an ordered pair, so the two orientations may share data. -/
theorem twinOfMasks (n : ℕ) (A B : ℕ → Board)
    (G H : Line → ℕ) (L : Cell → ℕ)
    (boards : ∀ i, i < n → FiveCells pool (A i) ∧ FiveCells pool (B i) ∧ Disjoint (A i) (B i))
    (avoid : ∀ x ∈ pool, ∀ i, (L x).testBit i = true → i < n ∧ x ∉ A i ∧ x ∉ B i)
    (left : ∀ e ∈ singles T g u, ∀ i, i < n → (G e).testBit i = true →
      3 ≤ (options (A i) g {e}).card)
    (right : ∀ e ∈ singles T g u, ∀ i, i < n → (H e).testBit i = true →
      3 ≤ (options (B i) g {e}).card)
    (hit : ∀ e ∈ singles T g u, ∀ f ∈ singles T g u, ∀ x ∈ pool,
      (G e &&& H f &&& L x) ≠ 0) : TwinTest T g u pool := by
  intro e he f hf x hx
  have yes : ∃ i, (G e &&& H f &&& L x).testBit i = true := by
    by_contra no
    apply hit e he f hf x hx
    apply Nat.eq_of_testBit_eq
    intro i
    have h : (G e &&& H f &&& L x).testBit i ≠ true := fun m => no ⟨i,m⟩
    simp [h]
  obtain ⟨i,m⟩ := yes
  simp only [Nat.testBit_and,Bool.and_eq_true] at m
  obtain ⟨hi,xa,xb⟩ := avoid x hx i m.2
  obtain ⟨a,b,ab⟩ := boards i hi
  exact ⟨A i,B i,a,b,ab,xa,xb,left e he i hi m.1.1,right f hf i hi m.1.2⟩

end EFL13M33Three.QuadNine.OddThree.LongRows
