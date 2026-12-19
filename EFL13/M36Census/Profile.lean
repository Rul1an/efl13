module
public import EFL13.M36Census.Check
public import EFL13.NextDec10.Pending79
@[expose] public section

namespace EFLM36Census
open Finset EFL13Geometry EFL13M32Pairs

theorem profile36 (all : ∀ ds ∈ roots 13 12 30, Node [] 13 ds ds)
    (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p15 : count Q 2 = 15) (t21 : count Q 3 = 21) (q0 : count Q 4 = 0)
    (f0 : count Q 5 = 0) : EFL13Completion.Colorable Q := by
  have rk (L) (l : L ∈ Q) : L.card ≤ 3 := by
    have hi := cap L l
    have absent (k : Nat) (zero : count Q k = 0) : L.card ≠ k := fun eq => by
      have pos : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,eq⟩⟩
      omega
    have := absent 4 q0
    have := absent 5 f0
    omega
  have eqT : T Q = Q.filter (·.card = 3) := by
    ext L
    simp only [mem_filter]
    exact ⟨fun ⟨l,h⟩ => ⟨l,le_antisymm (rk _ l) h⟩,fun ⟨l,h⟩ => ⟨l,h.ge⟩⟩
  apply profile_of_roots all g rk p15
  rw [eqT]
  exact t21.le
end EFLM36Census

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion EFLM36Census

def profiles78 := profiles79.erase (36,15,21,0,0)
def Pending78 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ profiles78

theorem count78 : profiles78.length = 78 ∧ profiles78.Nodup ∧
    (profiles78.filter (fun t => t.2.2.2.2 = 1)).length = 26 := by decide +kernel

theorem reduce78_of_rows (all : ∀ ds ∈ roots 13 12 30, Node [] 13 ds ds)
    (Q : Family) (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (m : Pending79 Q) : Colorable Q ∨ Pending78 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (36,15,21,0,0)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    exact .inl (profile36 all Q ⟨sz,lin,cov⟩ cap eq'.2.1 eq'.2.2.1 eq'.2.2.2.1 eq'.2.2.2.2)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
