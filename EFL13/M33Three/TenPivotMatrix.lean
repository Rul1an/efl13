module
public import EFL13.M33Three.TenPivotPaint
public import EFL13.M33Three.QuartetStream
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Finset

private theorem read_bit {α : Type} (f : α → Bool) (ps : List α) (k : Nat) :
    (pack f ps).testBit k = ((ps[k]?).map f).getD false := by
  induction ps generalizing k with
  | nil => simp [pack]
  | cons p tail ih =>
    cases k with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ k => exact (Nat.testBit_bit_succ _ _ _).trans (ih k)

theorem matrix_solve {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (ok : ps.all (valid core xs)=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (hit : ∀ a b c d : Fin xs.size, a<b → b<c → c<d →
      quartetOK (entry m a b) (entry m a c) (entry m a d) (entry m b c) (entry m b d) (entry m c d)=true) :
    Sol 4 (decoded core) (decoded xs.toList) := by
  apply from_ordered xs ps (List.all_eq_true.mp ok)
  intro g lin
  let word (i j : Fin 4) := pack (Triangle.accepts xs (g i) (g j)) ps
  have cellEq {i j : Fin 4} (lt : i<j) : entry m (g i) (g j)=some (word i j) := by
    have eq := beq_iff_eq.mp (List.all_eq_true.mp (rows (g i)) _ (List.mem_range.mpr (g j).isLt))
    exact eq.trans (ite_eq_left (lin i j (ne_of_lt lt)))
  have hh := hit (g 0) (g 1) (g 2) (g 3) (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
  rw [cellEq (show (0:Fin 4)<1 by decide),cellEq (show (0:Fin 4)<2 by decide),
      cellEq (show (0:Fin 4)<3 by decide),cellEq (show (1:Fin 4)<2 by decide),
      cellEq (show (1:Fin 4)<3 by decide),cellEq (show (2:Fin 4)<3 by decide)] at hh
  obtain ⟨k,bit⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp hh)
  simp only [Nat.testBit_and,Bool.and_eq_true] at bit
  have pass {i j : Fin 4} (lt : i<j) : (word i j).testBit k=true := by
    fin_cases i <;> fin_cases j <;> first | exact absurd lt (by decide) | exact bit.1.1.1.1.1 | exact bit.1.1.1.1.2 | exact bit.1.1.1.2 | exact bit.1.1.2 | exact bit.1.2 | exact bit.2
  cases h : ps[k]? with
  | none =>
    have contradiction := pass (show (0:Fin 4)<1 by decide)
    simp [word,read_bit,h] at contradiction
  | some p =>
    refine ⟨p,List.mem_of_getElem? h,?_⟩
    have fw (i j : Fin 4) (lt : i<j) : Triangle.accepts xs (g i) (g j) p=true := by
      simpa only [word,read_bit,h,Option.map_some,Option.getD_some] using pass lt
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact fw i j lt
    · have good := fw j i lt
      simpa only [Triangle.accepts,Nat.and_comm xs[(g j).val]! xs[(g i).val]!,
        bne_comm (a:=chosen p (g j)) (b:=chosen p (g i)),Bool.and_comm (decide (chosen p (g j)<13)) (decide (chosen p (g i)<13))]
        using good
end EFL13M33Three.TenPivot
