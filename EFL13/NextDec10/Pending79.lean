module
public import EFL13.NextDec10.Pending80
public import EFL13.M34.AllPairs12
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion

def profiles79 := remainingProfiles.erase (34,12,22,0,0)
def Pending79 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ profiles79
theorem count79 : profiles79.length = 79 ∧ profiles79.Nodup ∧
    (profiles79.filter (fun t => t.2.2.2.2 = 1)).length = 26 := by decide +kernel
theorem reduce79 (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (m : Pending80 Q) : Colorable Q ∨ Pending79 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (34,12,22,0,0)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    exact .inl (EFLM34NF.profile34 Q ⟨sz,lin,cov⟩ cap eq'.2.1 eq'.2.2.1 eq'.2.2.2.1 eq'.2.2.2.2)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
