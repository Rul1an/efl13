module
public import EFL13.M33Three.ReciprocalTwoBatchLongPairSparse
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
open LL NineRows
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option Elab.async false
open Bundles
open EFL13Geometry (Family)

def twinStamp (n x h : ℕ) := place n x (h%256) ||| place n x (h/256)
def hintStamp (n : ℕ) (u : ℕ × ℕ) :=
  if u.2 < 65536 then twinStamp n u.1 u.2 else
    twinStamp n u.1 (u.2%65536) ||| twinStamp n u.1 (u.2/65536)
def hinted (n : ℕ) (xs hints : List ℕ) := unionBits (hintStamp n) (xs.zip hints)

def Marks (n : ℕ) (xs : List ℕ) (z : ℕ) : Prop :=
  ∀ i j : ℕ, j < n → z.testBit (n*i+j) = true →
    ∃ x ∈ xs, x.testBit i = true ∧ x.testBit j = true

variable {n a b i j x h : ℕ} {xs ys hints : List ℕ}
theorem twinStampOK (hj : j < n) (bit : (twinStamp n x h).testBit (n*i+j) = true) :
    x.testBit i = true ∧ x.testBit j = true := by
  rw [twinStamp,Nat.testBit_or,Bool.or_eq_true] at bit
  exact bit.elim (place_ok hj) (place_ok hj)

theorem hintOK (eq : hinted n xs hints = a) : Marks n xs a := by
  intro r s hs bit
  rw [← eq,hinted] at bit
  obtain ⟨⟨u,v⟩,mem,bv⟩ := useBit bit
  refine ⟨u,(List.of_mem_zip mem).1,?_⟩
  unfold hintStamp at bv
  split at bv
  · exact twinStampOK hs bv
  rw [Nat.testBit_or,Bool.or_eq_true] at bv
  exact bv.elim (twinStampOK hs) (twinStampOK hs)

theorem combinePacked (l : Marks n xs a) (r : Marks n ys b) : Marks n (xs ++ ys) (a ||| b) := by
  intro i j hj bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with bit|bit
  · obtain ⟨u,m,h⟩ := l i j hj bit
    exact ⟨u,List.mem_append.mpr (Or.inl m),h⟩
  obtain ⟨u,m,h⟩ := r i j hj bit
  exact ⟨u,List.mem_append.mpr (Or.inr m),h⟩

theorem ofMarks {T : Family} {wide : Layer}
    (squares : ∀ z ∈ xs, ∀ i j : ℕ, ∀ hi : i < wide.length, ∀ hj : j < wide.length,
      z.testBit i = true → z.testBit j = true → PairWins T (base wide[i]) (base wide[j]))
    (ok : Marks wide.length xs a) : Good T wide (grid wide.length a) := by
  intro i j hi hj bit
  rw [grid,Nat.testBit_shiftRight] at bit
  obtain ⟨u,m,l,r⟩ := ok i j hj bit
  exact squares u m i j hi hj l r

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.PairClosure
