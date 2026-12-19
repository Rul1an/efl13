module
public import EFL13.M33Three.ReciprocalTwoBatchLongSquares
public import EFL13.M33Three.ReciprocalTwoBatchLongPairMove
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Squares
open Finset LL NineRows OrbitRows Bundles
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option autoImplicit false

structure Atlas (T : Family) (wide : Layer) where
  m : ℕ
  n : ℕ
  live : ℕ → Bool
  b : ℕ → ℕ
  s : ℕ → List Bool
  cache : ℕ → ℕ
  ok : ℕ → Family → Prop
  width : ∀ k, live k = true → n ≤ (s k).length
  correct : ∀ k, live k = true → cache k = tail m n (b k) (s k)
  long : ∀ i, ∀ hi : i < wide.length, ∀ k, (b k).testBit i = true → ok k (base wide[i])
  short : ∀ C, Need T 3 C → ∃ j < n, ∀ k, (s k)[j]? = some true → ok k C
  full : ∀ C, Full T C → ∃ j < m, ∀ k, (b k).testBit j = true → ok k C
  word : ∀ k, live k = true →
    ∃ (σ : Point ↪ Point) (f : Line → Shade) (v : Shade) (p : Board),
      firstNine.map σ = firstNine ∧ send σ T = T ∧ Works firstNine T f ∧
      LongBranches T f v p ∧ ∀ B, ok k B → Fits (fun e => f (e.map σ)) v B

variable {T : Family} {wide : Layer} {xs : List ℕ}
theorem squares (a : Atlas T wide)
    (proved : Certified a.live a.b a.cache wide.length (a.n*a.n+a.m) xs) :
    ∀ x ∈ xs, ∀ i j : ℕ, ∀ hi : i < wide.length, ∀ hj : j < wide.length,
      x.testBit i = true → x.testBit j = true → PairWins T (base wide[i]) (base wide[j]) := by
  intro x hx i j hi hj xi xj R ea eb rest
  obtain ⟨g,live,cover,eq⟩ := proved x hx
  have pick (w : ℕ) (hw : w < a.n*a.n+a.m) :
      ∃ k ∈ g, (tail a.m a.n (a.b k) (a.s k)).testBit w = true := by
    have hit : (unionBits a.cache g).testBit w = true := by
      rw [cover,Nat.testBit_two_pow_sub_one,decide_eq_true hw]
    obtain ⟨k,m,h⟩ := useBit hit
    rw [a.correct k (List.all_eq_true.mp live k m)] at h
    exact ⟨k,m,h⟩
  have last : ∃ k ∈ g, a.ok k (R 2) ∧ (a.ok k (R 3) ∨ R 3 = ∅) := by
    rcases rest with ⟨c,d⟩|⟨c,d⟩
    · obtain ⟨r,hr,cr⟩ := a.short _ c
      obtain ⟨u,hu,du⟩ := a.short _ d
      have lim : a.n*r+u < a.n*a.n := by
        have s := Nat.mul_le_mul_left a.n (Nat.succ_le_of_lt hr)
        rw [Nat.mul_succ] at s
        omega
      obtain ⟨k,m,z⟩ := pick _ (Nat.add_lt_add_right lim a.m)
      obtain ⟨p,q⟩ := high (a.width k (List.all_eq_true.mp live k m)) hu hr z
      exact ⟨k,m,cr k q,Or.inl (du k p)⟩
    obtain ⟨r,hr,cr⟩ := a.full _ c
    obtain ⟨k,m,z⟩ := pick r (by omega)
    exact ⟨k,m,cr k (low hr z),Or.inr d⟩
  obtain ⟨k,m,c,d⟩ := last
  obtain ⟨σ,f,z,p,e,t,r,l,fit⟩ := a.word k (List.all_eq_true.mp live k m)
  refine ⟨σ,f,z,p,e,t,r,l,?_⟩
  intro u
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl|rfl
  · rw [ea]
    exact fit _ (a.long i hi k (everyBit (eq.symm ▸ xi) k m))
  · rw [eb]
    exact fit _ (a.long j hj k (everyBit (eq.symm ▸ xj) k m))
  · exact fit _ c
  rcases d with d|d
  · exact fit _ d
  rw [d]
  exact ⟨fun _ h => False.elim (notMem_empty _ h),fun _ h => False.elim (notMem_empty _ h)⟩

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Squares
