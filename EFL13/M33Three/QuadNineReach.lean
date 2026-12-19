module
public import EFL13.M33Three.QuadNineJump
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
set_option maxHeartbeats 2600000
def Reach (last : List PairState) (l : List Bool) (q : PairState) :=
  ∀ (Y : Line) (A D : Duo) (τ : P ↪ P),
    (∀ i, Row Y (A i)) → Disjoint (A false) (A true) →
    (∀ i, D i ⊆ A i) → (∀ i, (D i).card + l.count i = (A i).card) →
    matchRep Y D τ q → ∃ t ∈ last, ∃ σ, matchRep Y A σ t

theorem reachEnd {last : List PairState} {q : PairState} (mem : q ∈ last) :
    Reach last [] q := by
  intro Y A D τ _ _ sub sizes rep
  have eq : D = A := by
    funext j
    apply eq_of_subset_of_card_le (sub j)
    simpa using (sizes j).symm.le
  exact ⟨q,mem,τ,eq ▸ rep⟩

theorem reachNext {last : List PairState} {q : PairState} {l : List Bool} {i : Bool}
    (next : List PairState) (links : List ℕ)
    (ok : zipOK (pairCheck q i next) (slots q i) links = true)
    (tail : ∀ t ∈ next, Reach last l t) : Reach last (i :: l) q := by
  intro Y A D τ rows ab sub sizes rep
  have pos : (D i).card < (A i).card := by
    have := sizes i
    rw [List.count_cons_self] at this
    omega
  obtain ⟨e,he,no⟩ := exists_mem_notMem_of_card_lt_card pos
  have off (f) (hf : f ∈ D i) : Disjoint f e :=
    (rows i).apart f (sub i hf) e he (fun eq => no (eq ▸ hf))
  have ne : e ∉ D (!i) := by
    intro g
    have dis : Disjoint (A i) (A (!i)) := by cases i;exact ab;exact ab.symm
    exact disjoint_left.mp dis he (sub _ g)
  obtain ⟨t,mt,σ,new⟩ := jump rep ((rows i).size e he) ((rows i).inside e he) off ne ok
  apply tail t mt Y A (added D i e) σ rows ab _ _ new
  · intro j
    by_cases h : j = i
    · subst j
      simpa only [added,↓reduceIte] using insert_subset he (sub i)
    · simpa only [added,h,↓reduceIte] using sub j
  · intro j
    by_cases h : j = i
    · subst j
      have s := sizes i
      rw [List.count_cons_self] at s
      simp only [added,↓reduceIte,card_insert_of_notMem no]
      omega
    · simpa [added,h,List.count_cons,Ne.symm h] using sizes j
end EFL13M33Three.QuadNine
