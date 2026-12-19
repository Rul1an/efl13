module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairSquare
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairCache
set_option autoImplicit false
structure Input where
  live : ℕ → Bool
  plane : ℕ → ℕ
variable {f : Input} {cache : ℕ → ℕ}
def Valid (d : Input) (c : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → d.live k = true → c k = d.plane k

def testRange (d : Input) (c : ℕ → ℕ) (lo hi : ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun k => !d.live k || c k == d.plane k

def splitAt (i : ℕ) (x y : ℕ → ℕ) (k : ℕ) := if k < i then x k else y k

theorem rangeOK {lo hi : ℕ} (hit : testRange f cache lo hi = true) :
    Valid f cache lo hi := by
  intro k low high onbit
  have h : k ∈ List.range' lo (hi-lo) := List.mem_range'_1.mpr ⟨low,by omega⟩
  have x := List.all_eq_true.mp hit _ h
  simpa [onbit] using x

theorem groupRange {lo mid hi : ℕ} {x y : ℕ → ℕ}
    (l : Valid f x lo mid) (r : Valid f y mid hi) :
    Valid f (splitAt mid x y) lo hi := by
  intro k low high onbit
  unfold splitAt
  split
  · exact l _ low (by omega) onbit
  exact r _ (by omega) high onbit


theorem sameRange {lo mid hi : ℕ}
    (l : Valid f cache lo mid) (r : Valid f cache mid hi) : Valid f cache lo hi := by
  intro k low high onbit
  by_cases lt : k < mid
  · exact l _ low lt onbit
  exact r _ (by omega) high onbit

theorem done {n : ℕ} (limit : ∀ {k}, f.live k = true → k < n)
    (proof : Valid f cache 0 n) (k : ℕ) (h : f.live k = true) : cache k = f.plane k :=
  proof k (Nat.zero_le k) (limit h) h

theorem reject : testRange ⟨fun _ => true,fun k => k⟩ (fun _ => 0) 0 2 = false := by decide +kernel
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairCache
