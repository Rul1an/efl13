module
public import EFL13.M33Three.TenPivotPaint
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Finset

def six (f : Nat → Nat → Bool) (a b c d : Nat) :=
  f a b && f a c && f a d && f b c && f b d && f c d

def smallCheck (xs : Array Nat) (ps : List Plan) (a b c d : Nat) :=
  !(six (fun i j => decide ((line xs[i]! ∩ line xs[j]!).card≤1)) a b c d) ||
    ps.any (fun p => six (fun i j => accepts xs i j p) a b c d)

def tailIndices (n a : Nat) := List.range' (a+1) (n-(a+1))
def smallRow (xs : Array Nat) (ps : List Plan) (a : Nat) :=
  (tailIndices xs.size a).all (fun b => (tailIndices xs.size b).all (fun c =>
    (tailIndices xs.size c).all (smallCheck xs ps a b c)))

private theorem in_tail {n : Nat} {a b : Fin n} (lt : a<b) : b.val ∈ tailIndices n a := by
  apply List.mem_range'_1.mpr
  have := a.isLt
  have := b.isLt
  change a.val<b.val at lt
  omega

private theorem comm (xs : Array Nat) (p : Plan) (i j : Nat) : accepts xs i j p=accepts xs j i p := by
  simp only [Triangle.accepts,Nat.and_comm xs[i]! xs[j]!,bne_comm (a:=chosen p i) (b:=chosen p j),
    Bool.and_comm (decide (chosen p i<13)) (decide (chosen p j<13))]

theorem small_solve {core : List Nat} (xs : Array Nat) (ps : List Plan)
    (ok : ps.all (valid core xs)=true)
    (rows : ∀ a : Fin xs.size, smallRow xs ps a=true) :
    Sol 4 (decoded core) (decoded xs.toList) := by
  apply from_ordered xs ps (List.all_eq_true.mp ok)
  intro g lin
  have inc {i j : Fin 4} (lt : i<j) := in_tail (g.strictMono lt)
  have tested := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (rows (g 0)) _ (inc (show (0:Fin 4)<1 by decide)))
      _ (inc (show (1:Fin 4)<2 by decide))) _ (inc (show (2:Fin 4)<3 by decide))
  have geo (i j : Fin 4) (ne : i≠j) := decide_eq_true (lin i j ne)
  have geom : six (fun i j => decide ((line xs[i]! ∩ line xs[j]!).card≤1)) (g 0) (g 1) (g 2) (g 3)=true := by
    simp only [six,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨geo 0 1 (by decide),geo 0 2 (by decide)⟩,geo 0 3 (by decide)⟩,
      geo 1 2 (by decide)⟩,geo 1 3 (by decide)⟩,geo 2 3 (by decide)⟩
  simp only [smallCheck,geom,Bool.not_true,Bool.false_or] at tested
  obtain ⟨p,hp,pass⟩ := List.any_eq_true.mp tested
  refine ⟨p,hp,?_⟩
  simp only [six,Bool.and_eq_true] at pass
  have forward (i j : Fin 4) (lt : i<j) : accepts xs (g i) (g j) p=true := by
    fin_cases i <;> fin_cases j <;> first | exact absurd lt (by decide) | exact pass.1.1.1.1.1 | exact pass.1.1.1.1.2 | exact pass.1.1.1.2 | exact pass.1.1.2 | exact pass.1.2 | exact pass.2
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact forward i j lt
  · rw [comm]; exact forward j i lt
end EFL13M33Three.TenPivot
