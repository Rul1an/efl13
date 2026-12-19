module
public import EFL13.Rainbow8.Split
public import EFL13.Rainbow8.Selected
@[expose] public section
namespace EFLRainbow8
open EFL13Completion EFLOuter8
theorem five (M : Fin 5 → Finset Nat)
    (bounds : ∀ i, ∀ e ∈ M i, e ∈ edges)
    (matchings : ∀ i, ∀ a ∈ M i, ∀ b ∈ M i, compatible a b = true) :
    ∃ color : Nat → Shade,
      (∀ a ∈ edges, ∀ b ∈ edges, a ≠ b → incident a b = true → color a ≠ color b) ∧
      (∀ i, ∀ a ∈ M i, ∀ b ∈ M i, a ≠ b → color a ≠ color b) :=
  five_of_selected (fun _ h n => selected h n) M bounds matchings
theorem color_key (k : Nat → Fin 6)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (deg : ∀ e ∈ crossings k, max (BKW.degL (crossings k) e.1) (BKW.degR (crossings k) e.2) ≤ 4) :
    Colorable (keyFamily edges k) :=
  split (fun _ h n => selected h n) k legal deg
end EFLRainbow8
