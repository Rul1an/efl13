module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairMove
public import EFL13.M33Three.ReciprocalTwoBatchLongSquares
public import EFL13.M33Three.QuadNineRowTransport
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
open Finset LL NineRows Bundles
open EFL13Geometry (Family)
open EFLOuter (img emb img_mask mask_injective)
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option maxRecDepth 8192

variable {T : Family} {wide : Layer} {roots : Rep} {p q : ℕ}
variable {old new : ℕ → ℕ} {xs : List ℕ}

/-- Forward image of a wide-row index, stored in one byte. -/
def toRow (q i : ℕ) := (q >>> (8*i)) % 256

def Action (T : Family) (wide : Layer) (q : ℕ) : Prop :=
  ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ T = T ∧
    ∀ i, ∀ hi : i < wide.length, ∃ h : toRow q i < wide.length,
      send σ (base wide[i]) = base wide[toRow q i]

def verify (roots : Rep) (wide : Layer) (p q : ℕ) : Bool :=
  (img p 8191 == 8191 && img p 511 == 511 && moveEdgeOK roots roots p) &&
    wide.zipIdx.all fun a =>
      if h : toRow q a.2 < wide.length then moveEdgeOK a.1 wide[toRow q a.2] p else false

theorem verify_sound (ok : verify roots wide p q = true) : Action (base roots) wide q := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at a
  refine ⟨emb p a.1.1,?_,moveEdgeOK_sound a.1.1 a.2,?_⟩
  · apply mask_injective
    rw [← img_mask p _ (fun _ => rfl),firstMask,a.1.2]
  intro i hi
  have zipped : (wide[i],i) ∈ wide.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have z := List.all_eq_true.mp b _ zipped
  change (if h : toRow q i < wide.length then moveEdgeOK wide[i] wide[toRow q i] p
    else false) = true at z
  split at z
  next h => exact ⟨h,moveEdgeOK_sound a.1.1 z⟩
  next => contradiction

def Good (T : Family) (wide : Layer) (grid : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, ∀ hi : i < wide.length, ∀ hj : j < wide.length,
    (grid i).testBit j = true → PairWins T (base wide[i]) (base wide[j])

def initial (xs : List ℕ) (i : ℕ) := unionBits (Squares.strip i) xs

theorem start (squares : ∀ x ∈ xs, ∀ i j : ℕ, ∀ hi : i < wide.length, ∀ hj : j < wide.length,
    x.testBit i = true → x.testBit j = true → PairWins T (base wide[i]) (base wide[j])) :
    Good T wide (initial xs) := by
  intro i j hi hj bit
  obtain ⟨x,hx,p⟩ := useBit (f := Squares.strip i) (l := xs) bit
  by_cases h : x.testBit i = true
  · exact squares x hx i j hi hj h (by simpa [Squares.strip,h] using p)
  simp [Squares.strip,h] at p

/-- Cache the initial rows in a separate certificate. -/
def save (n : ℕ) (old new : ℕ → ℕ) :=
  (List.range n).all fun i => old i == new i

theorem cache (before : Good T wide old) (ok : save wide.length old new = true) :
    Good T wide new := by
  intro i j hi hj hit
  have eq : old i = new i := eq_of_beq (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))
  exact before i j hi hj (by rwa [eq])

/-- Only new entries must be justified by the same action on both indices. -/
def advance (n q : ℕ) (old new : ℕ → ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j => !(new i).testBit j || (old i).testBit j ||
      (old (toRow q i)).testBit (toRow q j)

theorem step (act : Action T wide q) (before : Good T wide old)
    (ok : advance wide.length q old new = true) : Good T wide new := by
  intro i j hi hj hit
  have valid := List.all_eq_true.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))
    _ (List.mem_range.mpr hj)
  simp only [hit,Bool.not_true,Bool.false_or,Bool.or_eq_true] at valid
  rcases valid with stayed|moved
  · exact before i j hi hj stayed
  obtain ⟨σ,y,t,row⟩ := act
  obtain ⟨ri,ei⟩ := row i hi
  obtain ⟨rj,ej⟩ := row j hj
  apply pairMove y t
  rw [ei,ej]
  exact before _ _ ri rj moved

def full (n : ℕ) (_ : ℕ) := 2^n-1

theorem finish (cover : ∀ A, Need T 4 A → A ∈ wide.map base)
    (done : Good T wide (full wide.length)) : PairBank T := by
  intro A a B b
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (cover A a)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mt
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (cover B b)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mu
  apply done i j hi hj
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true hj]

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
