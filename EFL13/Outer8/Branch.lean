module
public import EFL13.Outer8.AnchorTree
@[expose] public section
namespace EFLOuter8
def everyDigit (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | d::ds => P d ∧ everyDigit P ds
theorem everyDigit_mem {P : Nat → Prop} (ds : List Nat) (all : everyDigit P ds) (d : Nat) (mem : d ∈ ds) : P d := by
  induction ds with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact all.1
    · exact ih all.2 rest
def NodeOK (s remaining : List Nat) (hi : Nat) (past : History) (v pow : Nat) :=
  goodCodes s (keyLeaves remaining hi past v pow)
theorem fork {s ms : List Nat} (m hi : Nat) (past : History) (v pow : Nat) (ds : List Nat)
    (eq : nextDigits m hi past = ds)
    (all : everyDigit (fun d => NodeOK s ms (max hi d) ((m,d)::past) (v+pow*d) (6*pow)) ds) :
    NodeOK s (m::ms) hi past v pow := by
  intro k hk
  obtain ⟨d,h,sub⟩ := List.mem_flatMap.mp hk
  exact everyDigit_mem ds all d (eq ▸ h) k sub
end EFLOuter8
