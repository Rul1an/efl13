module
public import EFL13.M33Three.QuartetParallel
@[expose] public section
namespace EFL13M33Three.Triangle.Packed.Lanes

def checkTail (m : Matrix) (rs : Array Row) (h t a b c : Nat) :=
  match entry m a b, entry m a c, entry m b c with
  | some x,some y,some z => parallel h t (c+1) (x &&& y &&& z) rs[a]! rs[b]! rs[c]!
  | _,_,_ => true

def checkBlock (n : Nat) (m : Matrix) (rs : Array Row) (h t a b : Nat) :=
  (List.range' (b+1) (n-(b+1))).all (checkTail m rs h t a b)

theorem block_at {n h t a b c d : Nat} {m : Matrix} {rs : Array Row}
    (rows : ∀ i j : Fin n, agrees (2^h) m rs[i.val]! i j=true)
    (bound : n ≤ 2^t) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n)
    (pass : checkBlock n m rs h t a b=true) :
    quartetOK (entry m a b) (entry m a c) (entry m a d) (entry m b c) (entry m b d) (entry m c d)=true := by
  have hh := List.all_eq_true.mp pass c (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  cases x : entry m a b with
  | none => rfl
  | some i =>
    cases y : entry m a c with
    | none => rfl
    | some j =>
      cases u : entry m a d with
      | none => rfl
      | some r =>
        cases z : entry m b c with
        | none => rfl
        | some k =>
          cases v : entry m b d with
          | none => rfl
          | some s =>
            cases l : entry m c d with
            | none => rfl
            | some p =>
              simp only [checkTail,x,y,z] at hh
              have nz := parallel_at u v l
                (rows ⟨a,by omega⟩ ⟨d,dn⟩) (rows ⟨b,by omega⟩ ⟨d,dn⟩) (rows ⟨c,by omega⟩ ⟨d,dn⟩)
                cd (Nat.lt_of_lt_of_le dn bound) hh
              simp only [quartetOK,bne_iff_ne]
              rw [Nat.and_assoc (i &&& j) r k,Nat.and_comm r k,← Nat.and_assoc]
              exact nz
end EFL13M33Three.Triangle.Packed.Lanes
