module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairGlue
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairNine
open Finset LL NineRows Bundles
open EFL13Geometry (Family)
open EFLOuter (img emb img_mask mask_injective)
set_option maxHeartbeats 9600000
set_option autoImplicit false
set_option maxRecDepth 8192

variable {T : Family} {wide : Layer} {roots : Rep} {p q : ℕ}
variable {old new : ℕ → ℕ} {xs : List ℕ}

open PairClosure (Marks place place_ok)

/-- Forward image of a wide-row index, stored in nine bits, least significant field first. -/
def toRow (q i : ℕ) := (q >>> (9*i)) % 512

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

/-- Only new entries must be justified by the same action on both indices. -/
def advance (n q : ℕ) (old new : ℕ → ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j => !(new i).testBit j || (old i).testBit j ||
      (old (toRow q i)).testBit (toRow q j)

theorem step (act : Action T wide q) (before : PairClosure.Good T wide old)
    (ok : advance wide.length q old new = true) : PairClosure.Good T wide new := by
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

def twinStamp (n x h : ℕ) := place n x (h%512) ||| place n x (h/512)
def hinted (n : ℕ) (xs hints : List ℕ) :=
  unionBits (fun u : ℕ × ℕ => twinStamp n u.1 u.2) (xs.zip hints)

variable {n x i j a h : ℕ} {hints : List ℕ}
theorem twinStampOK (hj : j < n) (bit : (twinStamp n x h).testBit (n*i+j) = true) :
    x.testBit i = true ∧ x.testBit j = true := by
  rw [twinStamp,Nat.testBit_or,Bool.or_eq_true] at bit
  exact bit.elim (place_ok hj) (place_ok hj)

theorem hintOK (eq : hinted n xs hints = a) : Marks n xs a := by
  intro r s hs bit
  rw [← eq,hinted] at bit
  obtain ⟨⟨u,v⟩,mem,bv⟩ := useBit bit
  refine ⟨u,(List.of_mem_zip mem).1,?_⟩
  exact twinStampOK (x := u) (h := v) hs bv

theorem boundary : toRow (256 + 512 * 313) 0 = 256 ∧
    toRow (256 + 512 * 313) 1 = 313 ∧
    PairClosure.toRow (256 + 512 * 313) 0 ≠ 256 ∧
    advance 2 0 (fun _ => 0) (fun _ => 1) = false ∧
    hinted 2 [1] [513] = 0 := by decide +kernel

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairNine
