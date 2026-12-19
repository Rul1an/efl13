module
public import EFL13.M33Three.LeafCrossSides
@[expose] public section
namespace EFL13M33Three.Cross

def pointTest (n : Nat) (xs : List Tint) :=
  (rowsGood (2^n-1) xs == 2^n-1) && xs.all (fun c => (c.c &&& c.d) == 0)

def PointGood (i : Nat) (xs : List Tint) :=
  (xs.map (Tint.read i)).Nodup ∧ ∀ x ∈ xs, Tint.read i x < 12

theorem pointGood {n i : Nat} {xs : List Tint} (h : pointTest n xs) (hi : i < n) :
    PointGood i xs := by
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · apply rowsRead (top := 2^n-1)
    rw [beq_iff_eq.mp eq,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  · intro x hx
    have r := congrArg (fun t : Nat => t.testBit i) (beq_iff_eq.mp (List.all_eq_true.mp ok x hx))
    simp only [Nat.testBit_and,Nat.zero_testBit] at r
    simp only [Tint.read]
    generalize x.a.testBit i = a, x.b.testBit i = b, x.c.testBit i = c, x.d.testBit i = d at *
    revert r
    revert a b c d
    decide

theorem atPoints {n : Nat} {points : List (List Tint)} (h : points.all (pointTest n))
    {x y : Sides} (s : Served n x y) :
    ∃ i < n, ∃ f : Bool, x.ok i f ∧ y.ok i (!f) ∧ ∀ p ∈ points, PointGood i p := by
  obtain ⟨i,hi,f,l,r⟩ := s
  exact ⟨i,hi,f,l,r,fun p hp => pointGood (List.all_eq_true.mp h p hp) hi⟩

end EFL13M33Three.Cross
