module
public import EFL13.Rank5Local.K8Atlas
@[expose] public section

namespace EFLK8Fourth
open EFLK8Transport EFLK8Reference EFLK8Address EFLK8Sparse EFLK8Rows

def below (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && below p n

private theorem below_spec {p : Nat → Bool} (h : below p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih ht lt
    · exact hl

def field (bits code i : Nat) := (code >>> (bits*i)) % (2^bits)
def back (bits f inv : Nat) := below (fun i => field bits inv (field bits f i) == i) (2^bits)
private theorem inject {bits f inv : Nat} (h : back bits f inv = true) :
    Function.Injective (fun i : Fin (2^bits) => (⟨field bits f i.val,Nat.mod_lt _ (by positivity)⟩ : Fin (2^bits))) := by
  intro i j eq
  have x : field bits inv (field bits f i.val) = i.val := beq_iff_eq.mp (below_spec (p := fun k => field bits inv (field bits f k) == k) h i.isLt)
  have y : field bits inv (field bits f j.val) = j.val := beq_iff_eq.mp (below_spec (p := fun k => field bits inv (field bits f k) == k) h j.isLt)
  exact Fin.ext (x.symm.trans ((congrArg (field bits inv) (congrArg Fin.val eq)).trans y))

def readsInv (a b c : Nat) (find : Nat → Nat) (z : Nat) : Bool :=
  let v := vertexCode z
  let s := anchorCode z
  let target := find (address z)
  let eq (i : Fin 4) code := word (quickEdge v) 4 code == digit target (anchorAt s i).val
  back 3 v (z >>> 68) && back 2 s (z >>> 92) &&
  eq 0 a && eq 1 b && eq 2 c && eq 3 (lastCode z)

theorem read_of_inverse {a b c z : Nat} {find : Nat → Nat} (h : readsInv a b c find z = true) :
    reads a b c find z = true := by
  simp only [readsInv,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨v,s⟩,e₀⟩,e₁⟩,e₂⟩,e₃⟩ := h
  simp only [reads,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨inject v,inject s⟩,e₀⟩,e₁⟩,e₂⟩,e₃⟩

theorem blockInv {zs : List Nat} (valid : zs.all (readsInv a b c find) = true)
    (target : ∀ i, EFL13Completion.Colorable (EFLK8Packing.family (unpack (find i))))
    (n : Nat) (hn : n ∈ zs.map key) (ok : Admissible (original a b c ++ [n])) :
    EFL13Completion.Colorable (EFLK8Packing.family (original a b c ++ [n])) :=
  block (List.all_eq_true.mpr (fun z hz => read_of_inverse (List.all_eq_true.mp valid z hz))) target n hn ok
end EFLK8Fourth
