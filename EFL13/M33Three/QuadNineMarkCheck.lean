module
public import EFL13.M33Three.QuadNineFixed
public import EFL13.M33Three.QuadNineVisit3
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort.Mark
open Finset LL EFL13Completion Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def fullRow : Family := {{1,2},{3,4},{5,6},{7,8}}
def fullCode : List ℕ := [6,24,96,384]
theorem fullEq : fullRow.image mask = fullCode.toFinset := by decide +kernel
def target := (allRows 3).filter fun r =>
  r.all fun m => !m.testBit 0 && !m.testBit 1 && !fullCode.contains m
abbrev Item := List ℕ × ℕ
def ticket (r : Item) : Stripe3.Ticket := (marks r.1,0,r.2)
def shade (s : ℕ) := middle (label s) {0,3}
def startOK (s : ℕ) :=
  packedOK s && (shade s != label s 0) && rootCheck s (shade s).val fullCode &&
  rootCheck s (label s 0).val fullCode
def valid (ss : List ℕ) (r : Item) :=
  (List.range ss.length).all fun k =>
    !r.2.testBit k || rootCheck ss[k]! (shade ss[k]!).val r.1
def common (ss : List ℕ) (rs : List Item) :=
  walk 3 (rs.map ticket) (marks (List.range ss.length))
theorem targetOK {R : Family} (row : Row firstNine R) (size : R.card = 3)
    (a : (0 : Point) ∉ support R) (b : (1 : Point) ∉ support R)
    (dis : Disjoint R fullRow) :
    ∃ r ∈ target, R.image mask = r.toFinset := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 3 R row size
  refine ⟨r,List.mem_filter.mpr ⟨m,List.all_eq_true.mpr ?_⟩,eq⟩
  intro i h
  have t := List.mem_toFinset.mpr h
  rw [← eq] at t
  obtain ⟨M,n,rfl⟩ := mem_image.mp t
  have no : mask M ∉ fullCode := by
    intro g
    have d := List.mem_toFinset.mpr g
    rw [← fullEq] at d
    obtain ⟨N,l,e⟩ := mem_image.mp d
    exact disjoint_left.mp dis n (mask_injective e ▸ l)
  have miss (i : Point) (h : i ∉ support R) : (mask M).testBit i.val = false := by
    exact Bool.eq_false_iff.mpr (fun x => h (mem_biUnion.mpr ⟨M,n,(bit_mask M i).mp x⟩))
  have p : (mask M).testBit 0 = false := miss 0 a
  have q : (mask M).testBit 1 = false := miss 1 b
  simp [p,q,no]

end EFL13M33Three.QuadNine.ThreeShort.Mark
