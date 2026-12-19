module
public import EFL13.SixQuad.NFKernel
@[expose] public section

/-! Mask-level enumeration, preserving the exclude-first/include-first sublist order. -/
namespace Q6Kernel
open NFKernel

def choose (k : Nat) : Nat → List Nat → List Nat → List (List Nat)
  | 0, held, _ => [held.reverse]
  | _ + 1, _, [] => []
  | n + 1, held, a :: rest =>
    choose k (n + 1) held rest ++
      if held.all (fun m => pairMask k m a) then choose k n (a :: held) rest else []

theorem choose_mem (k : Nat) {picked cs : List Nat} (h : picked.Sublist cs) (held : List Nat)
    (compatible : picked.Pairwise (fun a b => pairMask k a b = true))
    (cross : ∀ a ∈ held, ∀ b ∈ picked, pairMask k a b = true) :
    held.reverse ++ picked ∈ choose k picked.length held cs := by
  induction h generalizing held with
  | slnil => simp [choose]
  | @cons xs ys a _ ih =>
    cases xs with
    | nil => simp [choose]
    | cons x xs =>
      simp only [List.length_cons, choose, List.mem_append]
      exact Or.inl (ih held compatible cross)
  | @cons_cons xs ys a _ ih =>
    simp only [List.length_cons, choose, List.mem_append]
    refine Or.inr ?_
    have first : held.all (fun m => pairMask k m a) = true :=
      List.all_eq_true.mpr (fun x hx => cross x hx a (by simp))
    simp only [first, ite_true]
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp compatible
    have cross' : ∀ x ∈ a :: held, ∀ b ∈ xs, pairMask k x b = true := by
      intro x hx b hb
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha b hb
      · exact cross x hx b (List.mem_cons_of_mem _ hb)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (a :: held) hp cross'

def rows (k : Nat) (parts : List (Nat × List Nat)) : List (List Nat) :=
  parts.flatMap (fun (a,rest) => choose k 3 [a] rest)

theorem rows_append (k : Nat) (a b : List (Nat × List Nat)) :
    rows k (a ++ b) = rows k a ++ rows k b := by
  simp [rows, List.flatMap_append]

theorem rows_eq (k : Nat) (cs : List Nat) :
    rows k (layers cs) = choose k 4 [] cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [layers, rows_append, ih]
    simp only [rows, List.flatMap_cons, List.flatMap_nil, List.append_nil, choose, List.all_nil, ite_true]

def check (reps : List (List Nat)) (bs s : List Nat) (w : Witness) : Bool :=
  NFKernel.check reps bs s w && decide (w.1 < reps.length)

theorem block_append {k : Nat} {rep : List (List Nat)} {m : List Nat}
    {a b : List (Nat × List Nat)} {w v : List Witness}
    (h₁ : paired (check rep m) (rows k a) w = true)
    (h₂ : paired (check rep m) (rows k b) v = true) :
    paired (check rep m) (rows k (a ++ b)) (w ++ v) = true := by
  rw [rows_append]
  exact paired_append h₁ h₂

end Q6Kernel
