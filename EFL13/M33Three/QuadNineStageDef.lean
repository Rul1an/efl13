module
public import EFL13.M33Three.QuadNineNineAlign
public import EFL13.M33Three.QuadNineNineDirect
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset LL
open EFL13Geometry (Family)

def stageUsed (n : ℕ) (q : Four) : Rep :=
  (if 0 < n then q.1 else []) ++ (if 1 < n then q.2.1 else []) ++
  (if 2 < n then q.2.2.1 else []) ++ (if 3 < n then q.2.2.2 else [])

def stageFill (n : ℕ) (q : Four) (r : Rep) : Four :=
  (if n = 0 then r else q.1, if n = 1 then r else q.2.1,
   if n = 2 then r else q.2.2.1, if n = 3 then r else q.2.2.2)

def StageParent (n k : ℕ) (q : Four) (ts : List Four) : Prop :=
  ∀ r ∈ EFLSlots.matches k (EFLOuter.gen (stageUsed n q) 9 2 511),
    ∃ t ∈ ts, ∃ (γ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4)),
      firstNine.map γ = firstNine ∧ (∀ i : Fin 4, n < i.val → ρ i = i) ∧
      (∀ i : Fin 4, i.val ≤ n → send γ (named (stageFill n q r) i) = named t (ρ i))

end EFL13M33Three.QuadNine.NineRows
