module
public import EFL13.M33Three.ReciprocalTwoBatchLongTriple
public import EFL13.M33Three.ReciprocalTwoBatchBundles
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL Mono39 Walk8 Fork7 EFL13Completion Bundles
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
set_option autoImplicit false

/-- B includes all full rows first and maximal threes afterwards.
The tail reuses this prefix for 40, followed by the square for 33. -/
def tail (m n b : ℕ) (s : List Bool) : ℕ :=
  (b % 2^m) + 2^m * ((scatter 1 s % 2^n) * scatter n s)

theorem low {m n b i : ℕ} {s : List Bool} (hi : i < m)
    (h : (tail m n b s).testBit i = true) : b.testBit i = true := by
  have e : tail m n b s % 2^m = b % 2^m := by
    rw [tail,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have z := congrArg (fun x : ℕ => x.testBit i) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at z
  exact z.symm.trans h

theorem high {m n b i j : ℕ} {s : List Bool} (len : n ≤ s.length)
    (hi : i < n) (hj : j < n)
    (h : (tail m n b s).testBit (n*j+i+m) = true) :
    s[i]? = some true ∧ s[j]? = some true := by
  have e : (scatter 1 s).testBit i = s[i]'(hi.trans_le len) := by
    simpa using rectangle (w := 1) (v := 1) (i := 0) (by decide)
      (by decide) (hi.trans_le len)
  rw [tail,Nat.testBit_add,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt b (Nat.two_pow_pos m)),Nat.zero_add,
    rectangle (Nat.mod_lt _ (Nat.two_pow_pos n)) hi (hj.trans_le len),
    Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,e,Bool.and_eq_true] at h
  rw [List.getElem?_eq_getElem (hi.trans_le len),List.getElem?_eq_getElem (hj.trans_le len),
    h.1,h.2]
  exact ⟨rfl,rfl⟩

/-- One selector per normalized first row. The second row and both tail
coordinates must be indexed in that same normalization. -/
structure Grid where
  m : ℕ
  l : ℕ
  n : ℕ
  flag : ℕ → Bool
  b : ℕ → ℕ
  s : ℕ → List Bool
  groups : List (List ℕ)

def Grid.check (g : Grid) : Bool :=
  test g.flag g.b (fun k => tail g.m g.n (g.b k) (g.s k)) g.l (g.n*g.n+g.m) g.groups

def Need (T : Family) (d : ℕ) (A : Family) : Prop :=
  Row firstNine A ∧ A ⊆ net firstNine T ∧ Done T A d

def Full (T A : Family) : Prop :=
  Row firstNine A ∧ A ⊆ net firstNine T ∧ A.card = 4

def Win (T : Family) (R : Rows4) : Prop :=
  ∃ (σ : Point ↪ Point) (f : Line → Shade) (v : Shade) (p : Board),
    firstNine.map σ = firstNine ∧ send σ T = T ∧ Works firstNine T f ∧
    LongBranches T f v p ∧ ∀ i, Fits (fun e => f (e.map σ)) v (R i)

/-- The data-dependent obligations: row indices, the interpretation of a bit
in the normalized coordinates and a common palette witness for a flagged k. -/
structure Link (T A : Family) (g : Grid) (ok : ℕ → Family → Prop) : Prop where
  width : ∀ k, g.flag k = true → g.n ≤ (g.s k).length
  second : ∀ B, Need T 4 B → ∃ j < g.l, ∀ k, (g.b k).testBit j = true → ok k B
  short : ∀ C, Need T 3 C → ∃ j < g.n, ∀ k, (g.s k)[j]? = some true → ok k C
  full : ∀ C, Full T C → ∃ j < g.m, ∀ k, (g.b k).testBit j = true → ok k C
  word : ∀ k, g.flag k = true →
    ∃ (σ : Point ↪ Point) (f : Line → Shade) (v : Shade) (p : Board),
      firstNine.map σ = firstNine ∧ send σ T = T ∧ Works firstNine T f ∧
      LongBranches T f v p ∧ Fits (fun e => f (e.map σ)) v A ∧
      ∀ B, ok k B → Fits (fun e => f (e.map σ)) v B

def Bank (T : Family) : Prop :=
  ∀ A, Need T 4 A → ∃ g ok, Link T A g ok ∧ g.check = true

theorem win {T : Family} (bank : Bank T) (R : Rows4) (a : Need T 4 (R 0))
    (b : Need T 4 (R 1)) (cd : (Need T 3 (R 2) ∧ Need T 3 (R 3)) ∨
      (Full T (R 2) ∧ R 3 = ∅)) : Win T R := by
  obtain ⟨g,ok,L,h⟩ := bank _ a
  obtain ⟨i,hi,bi⟩ := L.second _ b
  unfold Grid.check at h
  have hit : ∃ k, g.flag k = true ∧ ok k (R 1) ∧ ok k (R 2) ∧ (ok k (R 3) ∨ R 3 = ∅) := by
    rcases cd with ⟨c,d⟩|⟨c,d⟩
    · obtain ⟨j,hj,cj⟩ := L.short _ c
      obtain ⟨r,hr,dr⟩ := L.short _ d
      have lim : g.n*j+r < g.n*g.n := by
        have u := Nat.mul_le_mul_left g.n (Nat.succ_le_of_lt hj)
        rw [Nat.mul_succ] at u
        omega
      obtain ⟨_,_,k,_,good,y,z⟩ := sound h hi (Nat.add_lt_add_right lim g.m)
      obtain ⟨t,u⟩ := high (L.width k good) hr hj z
      exact ⟨k,good,bi k y,cj k u,Or.inl (dr k t)⟩
    · obtain ⟨j,hj,cj⟩ := L.full _ c
      obtain ⟨_,_,k,_,good,y,z⟩ := sound h hi (show j < g.n*g.n+g.m by omega)
      exact ⟨k,good,bi k y,cj k (low hj z),Or.inr d⟩
  obtain ⟨k,good,u,v,w⟩ := hit
  obtain ⟨σ,f,z,p,e,t,r,l,x,y⟩ := L.word k good
  refine ⟨σ,f,z,p,e,t,r,l,?_⟩
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact x
  · exact y _ u
  · exact y _ v
  · rcases w with w|w
    · exact y _ w
    rw [w]
    exact ⟨fun _ h => False.elim (notMem_empty _ h),fun _ h => False.elim (notMem_empty _ h)⟩

theorem table {T : Family} (h : Bank T) : Table T := by
  intro R row sub sizing
  exact win h R ⟨row _,sub _,sizing 0⟩ ⟨row _,sub _,sizing 1⟩
    (Or.inl ⟨⟨row _,sub _,sizing 2⟩,⟨row _,sub _,sizing 3⟩⟩)

def LayerBank (layer : Layer) : Prop :=
  ∀ t ∈ layer, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
    EFL13Geometry.Linear T ∧ Bank T

theorem tables {layer : Layer} (h : LayerBank layer) : LongTables layer := by
  intro t ht T ls tr
  obtain ⟨lin,bank⟩ := h t ht T ls tr
  exact ⟨lin,table bank⟩

theorem third (h : LayerBank lev5) : ThirdFull := by
  intro t ht T ls tr R valid sz
  have z : R 3 = ∅ := card_eq_zero.mp (by simpa using sz 3)
  exact win (h t ht T ls tr).2 R
    ⟨valid.rows _,valid.sub _,Or.inl (by simpa using sz 0)⟩
    ⟨valid.rows _,valid.sub _,Or.inl (by simpa using sz 1)⟩
    (Or.inr ⟨⟨valid.rows _,valid.sub _,by simpa using sz 2⟩,z⟩)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
