module
public import EFL13.M33Three.LeafTableReduce
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

/-- A fixed witness is valid for a whole product of lists of forbidden colours. -/
def Check (G : ι → ι → Prop) (D : ι → ℕ) (A : ι → Finset C)
    (B : ι → ι → Option C) (W : ι → Finset C) :=
  (∀ a b, B a b = B b a) ∧
  (∀ a b, B a b ≠ none → G a b) ∧
  (∀ a b, ∀ i, B a b = some i → i ∉ A a ∧ i ∉ W a) ∧
  (∀ a b d, B a b ≠ none → B a b = B a d → b = d) ∧
  (∀ a, 5 ≤ 2 * D a + (assigned B a).card + (W a).card) ∧
  (∀ a b d, G a b → G a d → B a b = none → B a d = none → b = d) ∧
  (∀ a b, G a b → B a b = none → W a = ∅) ∧
  (∀ a, W a ⊆ pale ∧ Disjoint (W a) (A a)) ∧
  (∀ i, (univ.filter fun a => i ∈ W a).card ≤ 2)

instance {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {D : Fin n → ℕ}
    {B : Fin n → Fin n → Option C} {S W : Fin n → Finset C} :
    Decidable (Check G D S B W) := by
  letI : ∀ a b, Decidable (G a b) := inferInstanceAs (DecidableRel G)
  unfold Check
  infer_instance

theorem box {D : ι → ℕ} {S : ι → Finset C} (h : Check G D S B W)
    (size : ∀ a, (F a).card = D a) (inside : ∀ a, F a ⊆ S a) : Works G F pale := by
  obtain ⟨symm,edge,free,proper,pay,gap,cross,sub,twice⟩ := h
  refine ⟨B,W,symm,edge,?_,?_,?_,gap,cross,?_,twice⟩
  · intro a b i e
    have m := free a b i e
    exact ⟨fun u => m.1 (inside _ u),m.2⟩
  · intro a b d i e u
    exact proper a b d (by simp [e]) (e.trans u.symm)
  · intro a
    rw [size]
    exact pay a
  intro a i m
  exact ⟨(sub a).1 m,fun u => disjoint_left.mp (sub a).2 m (inside _ u)⟩

end Table
end EFL13M33Three.Outside.Regular.Leaf
