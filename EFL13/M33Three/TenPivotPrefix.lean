module
public import EFL13.M33Three.TenPivotMatrix

@[expose] public section
namespace EFL13M33Three.TenPivot
open Triangle.Packed

def prefixCheck (n : Nat) (m : Matrix) (a : Nat) :=
  (List.range' (a+1) (n-(a+1))).all (fun b => quartetBlock n m a b)

theorem prefix_pass {m : Matrix} {n a b c d : Nat} (ab : a<b) (bc : b<c) (cd : c<d) (hn : d<n)
    (pass : prefixCheck n m a=true) :
    quartetOK (entry m a b) (entry m a c) (entry m a d) (entry m b c) (entry m b d) (entry m c d)=true :=
  quartetBlock_at bc cd hn (List.all_eq_true.mp pass _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))

end EFL13M33Three.TenPivot
