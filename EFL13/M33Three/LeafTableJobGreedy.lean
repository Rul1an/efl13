module
public import EFL13.M33Three.LeafTableJobData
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
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

def partialOK (S : Scheme n k) (A : Fin n → Finset C) (f : Fin k → C) (r : ℕ) :=
  ∀ j : Fin k, j.val < r →
    f j ∉ (S.guardAt j).biUnion A ∧ (j ∈ S.bright → f j ∈ pale) ∧
    ∀ u ∈ S.prev j, u < j → f j ≠ f u

theorem prefixOK (d : ∀ a, (A a).card = D a) (ok : enough E D S) (r : ℕ) (bound : r ≤ k) :
    ∃ f, partialOK S A f r := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun j h => by omega⟩
  | succ r ih =>
    obtain ⟨f,good⟩ := ih (by omega)
    let j : Fin k := ⟨r,bound⟩
    let T := if j ∈ S.bright then pale else univ
    have le : ((S.guardAt j).biUnion A ∪ (S.prev j).image f).card < T.card := by
      have m := (card_union_le ((S.guardAt j).biUnion A) ((S.prev j).image f)).trans
        (Nat.add_le_add card_biUnion_le card_image_le)
      simp only [d] at m
      have h := m.trans_lt (ok.1 j)
      unfold T
      split <;> rename_i b
      · rw [show pale.card = 4 by decide]
        simpa [b] using h
      rw [card_univ,Fintype.card_fin]
      simpa [b] using h
    obtain ⟨i,u,v⟩ := exists_mem_notMem_of_card_lt_card le
    simp only [mem_union,not_or] at v
    let g := fun a => if a = j then i else f a
    have before (a) (h : a < j) : g a = f a := ite_eq_right h.ne
    refine ⟨g,?_⟩
    intro a ra
    have jr : j.val = r := rfl
    by_cases e : a = j
    · subst a
      rw [show g j = i from ite_eq_left rfl]
      refine ⟨v.1,fun b => by simpa [T,b] using u,?_⟩
      intro b t lt
      rw [before b lt]
      exact fun eq => v.2 (mem_image.mpr ⟨b,t,eq.symm⟩)
    have lt : a < j := by omega
    obtain ⟨m,l,r⟩ := good a (by omega)
    rw [before a lt]
    refine ⟨m,l,?_⟩
    intro b t u
    rw [before b (u.trans lt)]
    exact r b t u

theorem greedy (g : Local E A) (d : ∀ a, (A a).card = D a) (ok : enough E D S) :
    ∃ f, Good S A f := by
  obtain ⟨f,h⟩ := prefixOK d ok k le_rfl
  have inj (R : Finset (Fin k)) (r : ∀ j ∈ R, ∀ u ∈ R, u < j → u ∈ S.prev j) :
      Set.InjOn f ↑R := by
    intro j m u v e
    rcases lt_trichotomy j u with n|a|l
    · exact ((h u u.isLt).2.2 _ (r u v j m n) n e.symm).elim
    · exact a
    exact ((h j j.isLt).2.2 _ (r j m u v l) l e).elim
  exact ⟨f,fun a j m u => (h j j.isLt).1 (banSub g d ok m u),
    fun j => (h j j.isLt).2.1,fun a => inj _ (ok.2.2.1 a),inj _ ok.2.2.2⟩

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
