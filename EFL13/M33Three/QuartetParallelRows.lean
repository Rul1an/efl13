module
public import EFL13.M33Three.QuartetParallelBlock
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Lanes
open EFL13M33Three.ExtraPalette

def checkedRow (n h : Nat) (m : Matrix) (rs : Array Row) (i : Nat) :=
  (List.range n).all (agrees (2^h) m rs[i]! i)

def interval (n h t : Nat) (m : Matrix) (rs : Array Row) (a start stop : Nat) :=
  (List.range' start (stop-start)).all (checkBlock n m rs h t a)

theorem interval_at {n h t a b c d first last : Nat} {m : Matrix} {rs : Array Row}
    (rows : ∀ i : Fin n, checkedRow n h m rs i=true)
    (bound : n ≤ 2^t) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n)
    (lo : first≤b) (hi : b<last)
    (ok : interval n h t m rs a first last=true) :
    quartetOK (entry m a b) (entry m a c) (entry m a d) (entry m b c) (entry m b d) (entry m c d)=true := by
  apply block_at (h:=h) (rs:=rs) _ bound ab bc cd dn
  · exact List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  · intro i j
    exact List.all_eq_true.mp (rows i) _ (List.mem_range.mpr j.isLt)

theorem solve {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (rs : Array Row) (h t : Nat)
    (cov : potential core=xs.toList) (ok : ∀ p ∈ ps, valid core xs p=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (exactRows : ∀ i : Fin xs.size, checkedRow xs.size h m rs i=true)
    (bound : xs.size ≤ 2^t)
    (all : ∀ a : Fin xs.size, interval xs.size h t m rs a (a.val+1) xs.size=true) :
    FamilySol 4 core := by
  apply solve_quartets xs ps m cov ok rows
  intro a b c d ab bc cd
  exact interval_at exactRows bound ab bc cd d.isLt ab b.isLt (all a)
end EFL13M33Three.Triangle.Packed.Lanes
