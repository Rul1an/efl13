module
public import EFL13.M33Three.TrianglePacked
@[expose] public section

namespace EFL13M33Three.Triangle.Packed
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

def orderedTriangles (n : Nat) (m : Matrix) (i : Nat) :=
  (List.range' i (n-i)).all (fun j => (List.range' j (n-j)).all (fun k =>
    triangleOK (entry m i j) (entry m i k) (entry m j k)))

private theorem accepts_sym (xs : Array Nat) (i j : Nat) : accepts xs i j=accepts xs j i := by
  funext p
  simp only [accepts,Nat.and_comm xs[i]! xs[j]!,bne_comm (a:=chosen p i) (b:=chosen p j),
    Bool.and_comm (decide (chosen p i<13)) (decide (chosen p j<13))]

private theorem exchange₁ (a b c : Option Nat) : triangleOK a b c=triangleOK a c b := by
  cases a <;> cases b <;> cases c <;> try rfl
  rename_i x y z
  simp only [triangleOK,Nat.and_assoc,Nat.and_comm y z]
private theorem exchange₂ (a b c : Option Nat) : triangleOK a b c=triangleOK b a c := by
  cases a <;> cases b <;> cases c <;> try rfl
  rename_i x y z
  simp only [triangleOK,Nat.and_comm x y]

theorem ordered_solve {core : List Nat} (xs : Array Nat) (ps : List Plan) (m : Matrix)
    (cov : potential core=xs.toList) (ok : ∀ p ∈ ps, valid core xs p=true)
    (rows : ∀ i : Fin xs.size, checkRow xs ps m i=true)
    (hits : ∀ i : Fin xs.size, orderedTriangles xs.size m i=true) : ThreeSol core := by
  apply solve_matrix xs ps m cov ok rows
  have eq (a b : Fin xs.size) := beq_iff_eq.mp (List.all_eq_true.mp (rows a) _ (List.mem_range.mpr b.isLt))
  have symm (a b : Fin xs.size) : entry m a b=entry m b a := by
    rw [eq a b,eq b a]
    simp only [cell,inter_comm (line xs[a.val]!) (line xs[b.val]!),accepts_sym xs a b]
  let T (a b c : Fin xs.size) := triangleOK (entry m a b) (entry m a c) (entry m b c)=true
  have sorted (a b c : Fin xs.size) (ab : a≤b) (bc : b≤c) : T a b c := by
    have mem (x y : Fin xs.size) (le : x≤y) : y.val ∈ List.range' x.val (xs.size-x.val) :=
      List.mem_range'_1.mpr ⟨le,by have := x.isLt; have := y.isLt; omega⟩
    exact List.all_eq_true.mp (List.all_eq_true.mp (hits a) _ (mem a b ab)) _ (mem b c bc)
  have sw₁ (a b c : Fin xs.size) (h : T a b c) : T b a c := by
    simpa only [T,symm b a,exchange₁ (entry m a b) (entry m b c) (entry m a c)] using! h
  have sw₂ (a b c : Fin xs.size) (h : T a b c) : T a c b := by
    simpa only [T,symm c b,exchange₂ (entry m a c) (entry m a b) (entry m b c)] using! h
  intro i
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  let b : Fin xs.size := ⟨j,List.mem_range.mp hj⟩
  let c : Fin xs.size := ⟨k,List.mem_range.mp hk⟩
  change T i b c
  rcases le_total i b with ib|bi
  · rcases le_total b c with bc|cb
    · exact sorted _ _ _ ib bc
    · rcases le_total i c with ic|ci
      · exact sw₂ _ _ _ (sorted _ _ _ ic cb)
      · exact sw₂ _ _ _ (sw₁ _ _ _ (sorted _ _ _ ci ib))
  · rcases le_total i c with ic|ci
    · exact sw₁ _ _ _ (sorted _ _ _ bi ic)
    · rcases le_total b c with bc|cb
      · exact sw₁ _ _ _ (sw₂ _ _ _ (sorted _ _ _ bc ci))
      · exact sw₁ _ _ _ (sw₂ _ _ _ (sw₁ _ _ _ (sorted _ _ _ cb bi)))
end EFL13M33Three.Triangle.Packed
