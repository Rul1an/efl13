module
public import EFL13.M33Three.QuartetActions
public import EFL13.M33Three.QuartetParallelRows
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Least
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside ExtraPalette Finset Lanes

def segment (n h t : Nat) (m : Matrix) (rs : Array Lanes.Row) (ops : List Action) (a i j : Nat) :=
  (List.range' i (j-i)).all (fun b =>
    ops.any (earlier a b) || checkBlock n m rs h t a b)

theorem glue {n h t a i j k : Nat} {m : Matrix} {rs : Array Lanes.Row} {ops : List Action}
    (l : segment n h t m rs ops a i j=true) (r : segment n h t m rs ops a j k=true) :
    segment n h t m rs ops a i k=true := by
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp mem
  by_cases cut : b < j
  · exact List.all_eq_true.mp l b (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  · exact List.all_eq_true.mp r b (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

def Done (n h t : Nat) (m : Matrix) (rs : Array Lanes.Row) (ops : List Action) (a : Nat) : Prop :=
  interval n h t m rs a (a+1) n=true ∨ segment n h t m rs ops a (a+1) n=true

def drops (a : Nat) (r : Action) := decide (r.dest[a]! < a)
theorem skipped {n h t a : Nat} {m : Matrix} {rs : Array Lanes.Row} {ops : List Action}
    (drop : ops.any (drops a)=true) : Done n h t m rs ops a := by
  obtain ⟨r,hr,yes⟩ := List.any_eq_true.mp drop
  right
  apply List.all_eq_true.mpr
  intro b _
  apply Bool.or_eq_true_iff.mpr
  exact Or.inl (List.any_eq_true.mpr ⟨r,hr,decide_eq_true (Or.inl (of_decide_eq_true yes))⟩)

theorem solve_min {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (rs : Array Lanes.Row) (h t : Nat) (ops : List Action)
    (cov : potential core=xs.toList) (ok : ps.all (valid core xs)=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (exactRows : ∀ i : Fin xs.size, checkedRow xs.size h m rs i=true)
    (validOps : ops.all (checked core xs)=true)
    (bound : xs.size ≤ 2^t)
    (all : ∀ a : Fin xs.size, Done xs.size h t m rs ops a) :
    FamilySol 4 core := by
  apply matrix_least xs ps m cov ok rows
  intro a b c d ab bc cd first
  rcases all a with complete|step
  · exact interval_at exactRows bound ab bc cd d.isLt ab b.isLt complete
  have pass := List.all_eq_true.mp step b.val (List.mem_range'_1.mpr ⟨ab,by omega⟩)
  rcases Bool.or_eq_true_iff.mp pass with down|checkedBlock
  · obtain ⟨r,hr,success⟩ := List.any_eq_true.mp down
    rw [not_earlier (List.all_eq_true.mp validOps _ hr) first] at success
    contradiction
  · exact block_at (fun i j => List.all_eq_true.mp (exactRows i) j.val (List.mem_range.mpr j.isLt))
      bound ab bc cd d.isLt checkedBlock
end EFL13M33Three.Triangle.Packed.Least
