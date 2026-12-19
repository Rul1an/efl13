module
public import EFL13.M33Three.LeafTableOrder
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ}  {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

structure Scheme (n k : ℕ) where
  tag : Fin n → Fin n → Option (Fin k)
  ask : Fin n → Finset (Fin k)
  row : Fin n → Finset (Fin k)
  bright : Finset (Fin k)
  guardAt : Fin k → Finset (Fin n)
  prev : Fin k → Finset (Fin k)

def enough (E : Fin n → Fin n → Prop) (D : Fin n → ℕ) (S : Scheme n k) :=
  (∀ j, (∑ x ∈ S.guardAt j, D x) + (S.prev j).card < if j ∈ S.bright then 4 else 6) ∧
  (∀ a, ∀ j ∈ S.row a, a ∈ S.guardAt j ∨
      (D a = 1 ∧ ∃ x ∈ S.guardAt j, a ≠ x ∧ ¬ E a x)) ∧
  (∀ a, ∀ j ∈ S.row a, ∀ u ∈ S.row a, u < j → u ∈ S.prev j) ∧
  (∀ j ∈ S.bright, ∀ u ∈ S.bright, u < j → u ∈ S.prev j)

def cells (E : Fin n → Fin n → Prop) (D : Fin n → ℕ) (S : Scheme n k) :=
  (∀ a b, S.tag a b = S.tag b a) ∧
  (∀ a b, S.tag a b ≠ none → E a b) ∧
  (∀ a b j, S.tag a b = some j → j ∈ S.row a ∧ j ∉ S.ask a) ∧
  (∀ a b d, S.tag a b ≠ none → S.tag a b = S.tag a d → b = d) ∧
  (∀ a, 5 ≤ 2 * D a + (univ.filter fun b => S.tag a b ≠ none).card + (S.ask a).card) ∧
  (∀ a b d, E a b → E a d → S.tag a b = none → S.tag a d = none → b = d) ∧
  (∀ a b, E a b → S.tag a b = none → S.ask a = ∅) ∧
  (∀ a, S.ask a ⊆ S.row a ∧ S.ask a ⊆ S.bright) ∧
  (∀ j, (univ.filter fun a => j ∈ S.ask a).card ≤ 2)

def test (E : Fin n → Fin n → Prop) (D : Fin n → ℕ) (S : Scheme n k) :=
  enough E D S ∧ cells E D S

variable {S : Scheme n k}

instance [DecidableRel E] : Decidable (test E D S) := by
  letI : ∀ a b, Decidable (E a b) := inferInstanceAs (DecidableRel E)
  letI : Decidable (enough E D S) := by
    unfold enough
    infer_instance
  letI : Decidable (cells E D S) := by
    unfold cells
    infer_instance
  unfold test
  infer_instance

structure Good (S : Scheme n k) (A : Fin n → Finset C) (f : Fin k → C) : Prop where
  free : ∀ a, ∀ j ∈ S.row a, f j ∉ A a
  pale : ∀ j ∈ S.bright, f j ∈ Table.pale
  same : ∀ a, Set.InjOn f ↑(S.row a)
  lit : Set.InjOn f ↑S.bright

theorem banSub (g : Local E A) (d : ∀ a, (A a).card = D a) (ok : enough E D S)
    {a : Fin n} {j : Fin k} (m : j ∈ S.row a) : A a ⊆ (S.guardAt j).biUnion A := by
  rcases ok.2.1 a j m with t|⟨one,x,hx,ne,no⟩
  · exact fun _ u => mem_biUnion.mpr ⟨a,t,u⟩
  obtain ⟨i,u,v⟩ := g.share _ _ ne no
  obtain ⟨b,e⟩ := card_eq_one.mp ((d a).trans one)
  rw [e,mem_singleton] at u
  rw [e,← u]
  exact singleton_subset_iff.mpr (mem_biUnion.mpr ⟨x,hx,v⟩)

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
