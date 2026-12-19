module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo0
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def rowCheck (a b c d : ℕ) (t : Rep) :=
  test b c d t (kit.lookup bundle a b t)

theorem joinRows {f : Rep → Bool} {x y : List Rep}
    (a : x.all f = true) (b : y.all f = true) : (x ++ y).all f = true := by
  simp only [List.all_append,a,b,Bool.true_and]

theorem dispatch
    (p4300 : (kit.heads 4).all (rowCheck 4 3 0 0) = true)
    (p4210 : (kit.heads 4).all (rowCheck 4 2 1 0) = true)
    (p4111 : (kit.heads 4).all (rowCheck 4 1 1 1) = true)
    (p3310 : (kit.heads 3).all (rowCheck 3 3 1 0) = true)
    (p3220 : (kit.heads 3).all (rowCheck 3 2 2 0) = true)
    (p3211 : (kit.heads 3).all (rowCheck 3 2 1 1) = true)
    (p2221 : (kit.heads 2).all (rowCheck 2 2 2 1) = true)
    : Book := by
  intro a b c d hs t ht
  simp only [shape7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact List.all_eq_true.mp p4300 t ht
  · exact List.all_eq_true.mp p4210 t ht
  · exact List.all_eq_true.mp p4111 t ht
  · exact List.all_eq_true.mp p3310 t ht
  · exact List.all_eq_true.mp p3220 t ht
  · exact List.all_eq_true.mp p3211 t ht
  · exact List.all_eq_true.mp p2221 t ht

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.Shared.Close
