module
public import EFL13.M33Three.QuadNineChunks3
public import EFL13.M33Three.QuadNineRowsTwo
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxRecDepth 16384
def lowRows := rs.take 78
def next (x : Ticket) (tail : List Ticket) :=
  front 1 2 (neighbors x tail) (neighbors x (rs.drop 78)) (full D &&& x.2.2)
def sectionOK (start n : ℕ) := part next n (lowRows.drop start)
def remains (start : ℕ) := visit next (lowRows.drop start)
theorem through (start n : ℕ) (a : sectionOK start n = true) (b : remains (start+n) = true) :
    remains start = true := by
  apply joinPart next n _ a
  rw [List.drop_drop]
  exact b
theorem last : remains 78 = true := by decide +kernel
theorem allOK (h : remains 0 = true) : pass 1 78 rs D = true := by
  change ((rs.drop 78).all (fun v => decide (0 < v.2.1)) && visit next lowRows) = true
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel,h⟩
end EFL13M33Three.QuadNine.Stripe3.Two
