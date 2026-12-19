module
public import EFL13.M33Three.ReciprocalTwoBatchLongNeed18
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.NeedShared
open Finset LL NineRows OrbitRows OddFour.Tables Pilot18.Bridge
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def edgesOK (r E : Rep) : Bool :=
  E.all fun m =>
    let e := EFLMask.decode 13 m
    decide (e ⊆ firstNine) && decide (e.card = 2) &&
    r.all (fun n => !(decide (e ⊆ EFLMask.decode 13 n)))

theorem toLegal {r E : Rep} (test : edgesOK r E = true) :
    ∀ m ∈ E, legalEdge r m := by
  unfold edgesOK at test
  intro m hm
  have z := List.all_eq_true.mp test m hm
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not] at z
  refine ⟨z.1.1,z.1.2,?_⟩
  intro M hM
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hM)
  exact z.2 n hn

theorem prefixCover {r E : Rep} {big small : Layer} {m l c : ℕ}
    (tr : ∀ M ∈ base r, M.card = 3)
    (eq4 : fastRows r 4 ++ small.filter (stalls E) = big)
    (sz : big.length = l) (rest : (small.filter (stalls E)).length = c)
    (add : l = m + c) :
    ∀ A, Full (base r) A → A ∈ (big.take m).map base := by
  rintro A ⟨row,sub,size⟩
  obtain ⟨t,mt,eq⟩ := OrbitRows.cover tr row sub size
  have count := congrArg List.length eq4
  rw [List.length_append,rest,sz,add] at count
  have len : (fastRows r 4).length = m := Nat.add_right_cancel count
  rw [← eq4,List.take_left' len,fastRowsEq]
  exact List.mem_map.mpr ⟨t,mt,eq.symm⟩

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.NeedShared
