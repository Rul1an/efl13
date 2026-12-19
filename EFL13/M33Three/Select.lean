module
public import EFL13.M33Three.Pivot
public import EFL13.M22.Kernel
@[expose] public section

namespace EFL13M33Stars
open EFL13Geometry EFL13RankSixCatalogue Finset

def atPoint (p a : Nat) : Line := line (mask p ||| a)
def chosen (Q : Family) (p a : Nat) : Bool := decide (atPoint p a ∈ Q)

/-- A finite check confined to the list of legal edges, independent of the family. -/
def distinctEdges (edges : List Nat) (p : Nat) : Bool :=
  edges.all (fun a => edges.all (fun b => a == b || a &&& b == 0 ||
    (atPoint p a != atPoint p b && decide (1 < ((atPoint p a) ∩ (atPoint p b)).card))))

theorem chosen_disjoint (Q : Family) (lin : Linear Q) (edges : List Nat) (p : Nat)
    (nodup : edges.Nodup) (valid : distinctEdges edges p = true) :
    (edges.filter (chosen Q p)).Pairwise (fun a b => a &&& b = 0) := by
  let ms := edges.filter (chosen Q p)
  have different : ms.Pairwise (· ≠ ·) := nodup.filter _
  apply different.imp_of_mem
  intro a b ha hb ne
  obtain ⟨hea,hqa⟩ := List.mem_filter.mp ha
  obtain ⟨heb,hqb⟩ := List.mem_filter.mp hb
  have pair := List.all_eq_true.mp (List.all_eq_true.mp valid a hea) b heb
  by_contra hit
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at pair
  obtain h|h := pair
  · exact h.elim ne hit
  · have bound := lin _ (of_decide_eq_true hqa) _ (of_decide_eq_true hqb) h.1
    omega

end EFL13M33Stars
