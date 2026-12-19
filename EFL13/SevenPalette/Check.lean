module
public import EFL13.Rainbow8.Palettes
@[expose] public section
namespace EFLSeven
open EFLRainbow8
def color (c m : Nat) : Fin 7 := ⟨(c >>> (3 * edges.idxOf m)) % 8 % 7, Nat.mod_lt _ (by decide)⟩
def star (c : Nat) (M : List Nat) := ∀ a ∈ M, ∀ b ∈ M, a < b → color c a ≠ color c b
def proper (c : Nat) := ∀ a ∈ edges, ∀ b ∈ edges, a < b → incident a b = true → color c a ≠ color c b
def Good (B codes : List Nat) := codes.Nodup ∧ codes.length = 4 ∧
  (∀ c ∈ codes, proper c ∧ star c [3,12,48,192] ∧ star c B ∧
    ∀ x ∈ [3,12,48,192] ++ B, color c x ≠ 0) ∧
  (∀ e ∈ edges, (codes.filter (fun c => color c e = 0)).length ≤ 1)
instance (B codes : List Nat) : Decidable (Good B codes) := by
  unfold Good proper star
  infer_instance
end EFLSeven
