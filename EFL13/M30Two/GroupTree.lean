module
public import EFL13.M30Two.GroupCover
@[expose] public section
namespace EFLM30Two.Pivot
open EFLM30Two
inductive Cert where
  | leaf (colour : Nat)
  | fork (x y : Fin 13) (children : List Cert)

def aligned (test : Nat → Cert → Bool) : List Nat → List Cert → Bool
  | [],[] => true
  | n::ns,c::cs => test n c && aligned test ns cs
  | _,_ => false

theorem aligned_sound {P : Nat → Prop} (test : Nat → Cert → Bool) (ns : List Nat) (cs : List Cert)
    (ok : aligned test ns cs = true) (deriveP : ∀ n c, test n c = true → P n) : ∀ n ∈ ns, P n := by
  induction ns generalizing cs with
  | nil => simp
  | cons m ms ih =>
    cases cs with
    | nil => simp [aligned] at ok
    | cons c cs =>
      obtain ⟨hit,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨deriveP _ _ hit,ih _ tail⟩

def verify : Nat → List Nat → List Nat → Cert → Bool
  | 0,_,_,_ => false
  | _+1,s,p,.leaf c => rowsOK [(s++p,c)]
  | d+1,s,p,.fork x y cs => decide (x≠y) && !(s.any (fits x y)) &&
      aligned (fun m c => verify d (m::s) (next m p) c) (p.filter (fits x y)) cs

theorem sound (d : Nat) (s p : List Nat) (c : Cert) (ok : verify d s p c = true) : State s p := by
  induction d generalizing s p c with
  | zero => simp [verify] at ok
  | succ d ih =>
    cases c with
    | leaf v => exact EFLM30Two.leaf s p v ok
    | fork x y cs =>
      obtain ⟨test,children⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨diff,free⟩ := Bool.and_eq_true_iff.mp test
      exact split x y (of_decide_eq_true diff) s p (by simpa using free)
        (aligned_sound _ _ cs children (fun n t h => ih _ _ t h))
end EFLM30Two.Pivot
